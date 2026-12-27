/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio.ProtocolOrderSpec

/-!
# Deadlock-Free Secret-Independent IO Wave Schedule for `x25519_4bio` (`ProtocolWave`)

Constructs the concrete 76,655-token IO wave schedule `x4IoWave` across all 6 phases
(`init`, `255 × lad`, `fin`, `18 × sg`, `sg18`, `last`) using run-length encoded phase templates,
certifies each local phase wave by pure kernel `decide`, and proves:
1. `x4IoWave_unblocked`: `TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder x4IoWave ⟨0, 0, 0, 0⟩`
2. `x4IoWave_progress`: `schedProgress x4IoWave ⟨0, 0, 0, 0⟩ = ⟨x4TotLen 0, ..., x4TotLen 3⟩`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa

@[expose] public section

/-! ## 1. Compact RLE Wave Schedules & Local Phase Checker -/

/-- Expand a run-length encoded schedule `[(cid, count), ...]`. -/
def expandRle (xs : List (CoreId × Nat)) : List CoreId :=
  (xs.map fun p => List.replicate p.2 p.1).flatten

/-- Init phase IO wave (`66` tokens: `⟨0,0,0,0⟩ → ⟨41,9,8,8⟩`). -/
def initWave : List CoreId :=
  expandRle [(0, 41), (1, 9), (2, 8), (3, 8)]

/-- One Montgomery ladder round IO wave (`297` tokens: `+ ⟨74,61,73,89⟩`, parity-independent). -/
def ladWave : List CoreId :=
  expandRle
    [(0, 2), (1, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2),
     (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 1), (3, 2), (1, 2), (3, 2),
     (1, 2), (3, 2), (1, 2), (3, 2), (1, 2), (3, 2), (1, 2), (3, 2), (1, 2), (3, 2), (1, 2),
     (3, 2), (1, 3), (0, 3), (1, 2), (0, 2), (1, 2), (0, 2), (1, 2), (0, 2), (1, 2), (0, 2),
     (1, 2), (0, 2), (1, 2), (0, 2), (1, 2), (0, 1), (1, 1), (3, 3), (2, 3), (3, 2), (2, 2),
     (3, 2), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2), (3, 2),
     (2, 1), (3, 2), (0, 17), (1, 10), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1),
     (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 9), (2, 10), (3, 10),
     (2, 2), (3, 1), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2), (3, 2), (2, 2),
     (3, 2), (2, 2), (3, 2), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 10), (3, 1),
     (0, 1), (3, 1), (0, 1), (3, 1), (0, 10), (3, 1), (2, 1), (3, 1), (2, 1), (3, 3), (0, 1),
     (3, 2), (0, 1), (3, 17), (0, 1), (1, 1), (2, 1)]

/-- Final ladder cswap + SafeGCD init IO wave (`104` tokens: `+ ⟨34,38,16,16⟩`). -/
def finWave : List CoreId :=
  expandRle
    [(0, 1), (1, 1), (2, 1), (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2),
     (0, 2), (2, 2), (0, 2), (2, 2), (0, 2), (2, 2), (0, 3), (2, 1), (3, 2), (1, 2), (3, 2),
     (1, 2), (3, 2), (1, 2), (3, 2), (1, 2), (3, 2), (1, 2), (3, 2), (1, 2), (3, 2), (1, 2),
     (3, 2), (1, 3), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 1),
     (1, 1), (0, 1), (1, 1), (0, 1), (1, 1), (0, 9), (1, 13)]

/-- One interior SafeGCD round (`r < 18`) IO wave (`37` tokens: `+ ⟨13,12,12,0⟩`). -/
def sgWave : List CoreId :=
  expandRle [(0, 8), (1, 3), (0, 1), (1, 2), (2, 10), (0, 4), (1, 7), (2, 2)]

/-- SafeGCD round `18` IO wave (`32` tokens: `+ ⟨13,7,12,0⟩`). -/
def sg18Wave : List CoreId :=
  expandRle [(0, 8), (1, 3), (0, 1), (1, 2), (2, 10), (0, 4), (1, 2), (2, 2)]

/-- Final 2-divstep + output + halt IO wave (`52` tokens: `+ ⟨39,3,10,0⟩`). -/
def lastWave : List CoreId :=
  expandRle
    [(0, 4), (1, 3), (0, 1), (2, 3), (0, 1), (2, 1), (0, 1), (2, 1), (0, 1), (2, 1),
     (0, 1), (2, 1), (0, 1), (2, 1), (0, 1), (2, 1), (0, 1), (2, 1), (0, 27)]

/-- Complete secret-independent 76,655-token IO wave schedule for `x25519_4bio`. -/
def x4IoWave : List CoreId :=
  initWave ++ (List.replicate 255 ladWave).flatten ++ finWave ++
    (List.replicate 18 sgWave).flatten ++ sg18Wave ++ lastWave

end

/-! ## 2. Generic Local Wave Checker & Soundness -/

private def vec4Add (a b : Vec4 Nat) : Vec4 Nat :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3⟩

private theorem vec4Add_get (a b : Vec4 Nat) (c : CoreId) :
    (vec4Add a b).get c = a.get c + b.get c := by
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

private theorem vec4Add_zero (a : Vec4 Nat) : vec4Add a ⟨0, 0, 0, 0⟩ = a := by
  rcases a with ⟨_, _, _, _⟩
  rfl

private theorem vec4Add_set_succ (a b : Vec4 Nat) (c : CoreId) :
    (vec4Add a b).set c ((vec4Add a b).get c + 1) = vec4Add a (b.set c (b.get c + 1)) := by
  rcases a with ⟨_, _, _, _⟩
  rcases b with ⟨_, _, _, _⟩
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl

private theorem schedProgress_append' (a b : List CoreId) (q : Vec4 Nat) :
    schedProgress (a ++ b) q = schedProgress b (schedProgress a q) := by
  induction a generalizing q with
  | nil => rfl
  | cons cid rest ih => exact ih _

private theorem schedProgress_vec4Add (w : List CoreId) (s loc : Vec4 Nat) :
    schedProgress w (vec4Add s loc) = vec4Add s (schedProgress w loc) := by
  induction w generalizing loc with
  | nil => rfl
  | cons cid rest ih =>
    simp only [schedProgress, vec4Add_set_succ]
    exact ih _

private theorem tokWaveUnblocked_append {a b : List CoreId} {q : Vec4 Nat}
    (ha : TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder a q)
    (hb : TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder b (schedProgress a q)) :
    TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder (a ++ b) q := by
  induction a generalizing q with
  | nil => exact hb
  | cons cid rest ih =>
    rcases ha with ⟨hk, hg, hr⟩
    exact ⟨hk, hg, ih hr hb⟩

/-- Two tokens agree on all FIFO/event-wait actions relevant to `TokWaveUnblocked`. -/
private def TokActionEq (g l : IoTok) : Prop :=
  match g, l with
  | .push f1 _, .push f2 _ => f1 = f2
  | .pushAny f1 _, .pushAny f2 _ => f1 = f2
  | .pop f1 _, .pop f2 _ => f1 = f2
  | .evWait m1, .evWait m2 => m1 = m2
  | .evSet _, .evSet _ | .evSet _, .evClr _ | .evSet _, .halt
  | .evClr _, .evSet _ | .evClr _, .evClr _ | .evClr _, .halt
  | .halt, .evSet _ | .halt, .evClr _ | .halt, .halt => True
  | _, _ => False

private theorem tokActionEq_shift (b : Vec4 Nat) (t : IoTok) :
    TokActionEq (shiftTok b t) t := by
  cases t <;> simp [shiftTok, TokActionEq]

private theorem evWait_of_x4EvBit {q : Vec4 Nat} {ev : BitVec 24} {mask : BitVec 32} {b : Nat}
    (hb : b < 11) (hm : mask = 1#32 <<< b) (hinv : X4OrdInv q ev) (ht : x4EvBit q b = true) :
    (mask &&& ev.zeroExtend 32) ≠ 0#32 := by
  intro hz
  have hbit := congrArg (fun v : BitVec 32 => v.getLsbD b) hz
  simp only [hm, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, show b < 32 by omega,
    Nat.sub_self, BitVec.getLsbD_one, Nat.lt_irrefl, decide_false, Bool.not_false,
    decide_true, Bool.true_and, hinv.2.2 b hb, ht] at hbit
  cases hbit

/-- Exact FIFO-level simulator along local wave `w`. -/
private def simWaveLv (wToks : CoreId → List IoTok) (lv : Vec4 Nat) :
    List CoreId → Vec4 Nat → Vec4 Nat
  | [], _ => lv
  | cid :: rest, loc =>
    let lv' := match (wToks cid).getD (loc.get cid) .halt with
      | .push f _ | .pushAny f _ => lv.set f (lv.get f + 1)
      | .pop f _ => lv.set f (lv.get f - 1)
      | _ => lv
    simWaveLv wToks lv' rest (loc.set cid (loc.get cid + 1))

/-- Boolean kernel checker certifying that local wave `w` is unblocked at every step. -/
private def checkLocalWave (wToks : CoreId → List IoTok) (evFn : Vec4 Nat → Nat → Bool)
    (lv : Vec4 Nat) : List CoreId → Vec4 Nat → Bool
  | [], _ => true
  | cid :: rest, loc =>
    let k := loc.get cid
    let lenOk := decide (k < (wToks cid).length)
    match (wToks cid).getD k .halt with
    | .push f _ | .pushAny f _ =>
      lenOk && decide (lv.get f < bioFifoDepth) &&
        checkLocalWave wToks evFn (lv.set f (lv.get f + 1)) rest (loc.set cid (k + 1))
    | .pop f _ =>
      lenOk && decide (0 < lv.get f) &&
        checkLocalWave wToks evFn (lv.set f (lv.get f - 1)) rest (loc.set cid (k + 1))
    | .evWait m =>
      lenOk && ((List.range 11).any fun b => decide (m = 1#32 <<< b) && evFn loc b) &&
        checkLocalWave wToks evFn lv rest (loc.set cid (k + 1))
    | _ =>
      lenOk && checkLocalWave wToks evFn lv rest (loc.set cid (k + 1))

private theorem list_getD_eq' {α : Type} (l : List α) (d : α) {i : Nat} (hi : i < l.length) :
    l.getD i d = l[i]'hi := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

private theorem checkLocalWave_sound {wToks : CoreId → List IoTok} {evFn : Vec4 Nat → Nat → Bool}
    {s : Vec4 Nat} {w : List CoreId} {lv loc : Vec4 Nat}
    (hchk : checkLocalWave wToks evFn lv w loc = true)
    (hlocLe : ∀ c, loc.get c ≤ (wToks c).length)
    (hTok : ∀ cid (k : Nat) (hkW : k < (wToks cid).length),
      ∃ hkG : s.get cid + k < (x4Toks cid).length,
        TokActionEq ((x4Toks cid)[s.get cid + k]'hkG) ((wToks cid)[k]'hkW))
    (hEv : ∀ loc' b, (∀ c, loc'.get c ≤ (wToks c).length) → b < 11 →
      evFn loc' b = true → x4EvBit (vec4Add s loc') b = true)
    (hLv : ∀ f, totPop x4Toks (vec4Add s loc) f ≤ totPush x4InitFifoLens x4Toks (vec4Add s loc) f ∧
      totPush x4InitFifoLens x4Toks (vec4Add s loc) f - totPop x4Toks (vec4Add s loc) f =
        lv.get f) :
    TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder w (vec4Add s loc) ∧
    (∀ f,
      totPop x4Toks (schedProgress w (vec4Add s loc)) f ≤
        totPush x4InitFifoLens x4Toks (schedProgress w (vec4Add s loc)) f ∧
      totPush x4InitFifoLens x4Toks (schedProgress w (vec4Add s loc)) f -
        totPop x4Toks (schedProgress w (vec4Add s loc)) f =
        (simWaveLv wToks lv w loc).get f) := by
  induction w generalizing lv loc with
  | nil => exact ⟨trivial, hLv⟩
  | cons cid rest ih =>
    dsimp only [checkLocalWave, simWaveLv] at hchk ⊢
    have hltW : loc.get cid < (wToks cid).length := by
      cases hget : (wToks cid).getD (loc.get cid) .halt <;> rw [hget] at hchk
      all_goals
        have h1 := (Bool.and_eq_true _ _ |>.mp hchk).1
        try exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).1
        try exact of_decide_eq_true h1
    have hgetEq : (wToks cid).getD (loc.get cid) .halt = (wToks cid)[loc.get cid]'hltW :=
      list_getD_eq' _ _ hltW
    rw [hgetEq] at hchk ⊢
    obtain ⟨hkG', hAct⟩ := hTok cid (loc.get cid) hltW
    have hkG : (vec4Add s loc).get cid < (x4Toks cid).length := by
      rw [vec4Add_get]
      exact hkG'
    have hEqG : (x4Toks cid)[(vec4Add s loc).get cid]'hkG =
        (x4Toks cid)[s.get cid + loc.get cid]'hkG' := by
      simp only [vec4Add_get]
    have hlocLe' : ∀ c, (loc.set cid (loc.get cid + 1)).get c ≤ (wToks c).length := fun c => by
      by_cases hc : c = cid
      · subst hc
        rw [Vec4.get_set_same]
        omega
      · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]
        exact hlocLe c
    have hstepRest : ∀ (lv' : Vec4 Nat),
        checkLocalWave wToks evFn lv' rest (loc.set cid (loc.get cid + 1)) = true →
        (∀ f,
          totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f ≤
            totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f ∧
          totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f -
            totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f = lv'.get f) →
        TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder rest
          ((vec4Add s loc).set cid ((vec4Add s loc).get cid + 1)) ∧
        (∀ f,
          totPop x4Toks (schedProgress rest
            ((vec4Add s loc).set cid ((vec4Add s loc).get cid + 1))) f ≤
            totPush x4InitFifoLens x4Toks (schedProgress rest
              ((vec4Add s loc).set cid ((vec4Add s loc).get cid + 1))) f ∧
          totPush x4InitFifoLens x4Toks (schedProgress rest
            ((vec4Add s loc).set cid ((vec4Add s loc).get cid + 1))) f -
            totPop x4Toks (schedProgress rest
              ((vec4Add s loc).set cid ((vec4Add s loc).get cid + 1))) f =
            (simWaveLv wToks lv' rest (loc.set cid (loc.get cid + 1))).get f) := by
      intro lv' hcr hlv'
      rw [vec4Add_set_succ]
      exact ih hcr hlocLe' hlv'
    cases htkL : (wToks cid)[loc.get cid]'hltW with
    | push f idx =>
      rw [htkL] at hchk hAct
      have ⟨h1, hcr⟩ := Bool.and_eq_true _ _ |>.mp hchk
      have hcap : lv.get f < bioFifoDepth := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
      cases htkG : (x4Toks cid)[(vec4Add s loc).get cid]'hkG with
      | push f' idx' =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        dsimp only [TokActionEq] at hAct
        subst hAct
        have hlv' : ∀ f0,
            totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ≤
              totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ∧
            totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 -
              totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 =
              (lv.set f' (lv.get f' + 1)).get f0 := fun f0 => by
          rw [← vec4Add_set_succ, totPush_set_succ x4InitFifoLens x4Toks _ cid hkG f0,
            totPop_set_succ x4Toks _ cid hkG f0, hEqG, htkG]
          have ⟨hlo0, heq0⟩ := hLv f0
          by_cases hf : f0 = f'
          · subst hf
            simp only [↓reduceIte, Nat.add_zero, Vec4.get_set_same]
            omega
          · simp only [Ne.symm hf, ↓reduceIte, Nat.add_zero, Vec4.get_set_of_ne _ (Ne.symm hf)]
            exact ⟨hlo0, heq0⟩
        obtain ⟨hR, hEnd⟩ := hstepRest _ hcr hlv'
        refine ⟨⟨hkG, fun _ _ => ?_, hR⟩, hEnd⟩
        rw [hEqG, htkG]
        have := (hLv f').2
        omega
      | pushAny _ _ | pop _ _ | evSet _ | evClr _ | evWait _ | halt =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        exact False.elim hAct
    | pushAny f idx =>
      rw [htkL] at hchk hAct
      have ⟨h1, hcr⟩ := Bool.and_eq_true _ _ |>.mp hchk
      have hcap : lv.get f < bioFifoDepth := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
      cases htkG : (x4Toks cid)[(vec4Add s loc).get cid]'hkG with
      | pushAny f' idx' =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        dsimp only [TokActionEq] at hAct
        subst hAct
        have hlv' : ∀ f0,
            totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ≤
              totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ∧
            totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 -
              totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 =
              (lv.set f' (lv.get f' + 1)).get f0 := fun f0 => by
          rw [← vec4Add_set_succ, totPush_set_succ x4InitFifoLens x4Toks _ cid hkG f0,
            totPop_set_succ x4Toks _ cid hkG f0, hEqG, htkG]
          have ⟨hlo0, heq0⟩ := hLv f0
          by_cases hf : f0 = f'
          · subst hf
            simp only [↓reduceIte, Nat.add_zero, Vec4.get_set_same]
            omega
          · simp only [Ne.symm hf, ↓reduceIte, Nat.add_zero, Vec4.get_set_of_ne _ (Ne.symm hf)]
            exact ⟨hlo0, heq0⟩
        obtain ⟨hR, hEnd⟩ := hstepRest _ hcr hlv'
        refine ⟨⟨hkG, fun _ _ => ?_, hR⟩, hEnd⟩
        rw [hEqG, htkG]
        have := (hLv f').2
        omega
      | push _ _ | pop _ _ | evSet _ | evClr _ | evWait _ | halt =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        exact False.elim hAct
    | pop f idx =>
      rw [htkL] at hchk hAct
      have ⟨h1, hcr⟩ := Bool.and_eq_true _ _ |>.mp hchk
      have hpos : 0 < lv.get f := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
      cases htkG : (x4Toks cid)[(vec4Add s loc).get cid]'hkG with
      | pop f' idx' =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        dsimp only [TokActionEq] at hAct
        subst hAct
        have hlv' : ∀ f0,
            totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ≤
              totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ∧
            totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 -
              totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 =
              (lv.set f' (lv.get f' - 1)).get f0 := fun f0 => by
          rw [← vec4Add_set_succ, totPush_set_succ x4InitFifoLens x4Toks _ cid hkG f0,
            totPop_set_succ x4Toks _ cid hkG f0, hEqG, htkG]
          have ⟨hlo0, heq0⟩ := hLv f0
          by_cases hf : f0 = f'
          · subst hf
            simp only [↓reduceIte, Nat.add_zero, Vec4.get_set_same]
            omega
          · simp only [Ne.symm hf, ↓reduceIte, Nat.add_zero, Vec4.get_set_of_ne _ (Ne.symm hf)]
            exact ⟨hlo0, heq0⟩
        obtain ⟨hR, hEnd⟩ := hstepRest _ hcr hlv'
        refine ⟨⟨hkG, fun _ _ => ?_, hR⟩, hEnd⟩
        rw [hEqG, htkG]
        have := (hLv f').2
        omega
      | push _ _ | pushAny _ _ | evSet _ | evClr _ | evWait _ | halt =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        exact False.elim hAct
    | evWait m =>
      rw [htkL] at hchk hAct
      have ⟨h1, hcr⟩ := Bool.and_eq_true _ _ |>.mp hchk
      have hany := (Bool.and_eq_true _ _ |>.mp h1).2
      obtain ⟨b, hbMem, hbOk⟩ := List.any_eq_true.mp hany
      have hbLt : b < 11 := List.mem_range.mp hbMem
      have ⟨hmEq, hevB⟩ := Bool.and_eq_true _ _ |>.mp hbOk
      have hmVal : m = 1#32 <<< b := of_decide_eq_true hmEq
      cases htkG : (x4Toks cid)[(vec4Add s loc).get cid]'hkG with
      | evWait m' =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        dsimp only [TokActionEq] at hAct
        subst hAct
        have hlv' : ∀ f0,
            totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ≤
              totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ∧
            totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 -
              totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 = lv.get f0 :=
                fun f0 => by
          rw [← vec4Add_set_succ, totPush_set_succ x4InitFifoLens x4Toks _ cid hkG f0,
            totPop_set_succ x4Toks _ cid hkG f0, hEqG, htkG]
          simpa using hLv f0
        obtain ⟨hR, hEnd⟩ := hstepRest _ hcr hlv'
        refine ⟨⟨hkG, fun ev hinv => ?_, hR⟩, hEnd⟩
        rw [hEqG, htkG]
        rw [x4TokOrder_ordInv] at hinv
        exact evWait_of_x4EvBit hbLt hmVal hinv (hEv loc b hlocLe hbLt hevB)
      | push _ _ | pushAny _ _ | pop _ _ | evSet _ | evClr _ | halt =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        exact False.elim hAct
    | evSet _ | evClr _ | halt =>
      rw [htkL] at hchk hAct
      have hcr := (Bool.and_eq_true _ _ |>.mp hchk).2
      cases htkG : (x4Toks cid)[(vec4Add s loc).get cid]'hkG with
      | evSet _ | evClr _ | halt =>
        have hlv' : ∀ f0,
            totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ≤
              totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 ∧
            totPush x4InitFifoLens x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 -
              totPop x4Toks (vec4Add s (loc.set cid (loc.get cid + 1))) f0 = lv.get f0 :=
                fun f0 => by
          rw [← vec4Add_set_succ, totPush_set_succ x4InitFifoLens x4Toks _ cid hkG f0,
            totPop_set_succ x4Toks _ cid hkG f0, htkG]
          simpa using hLv f0
        obtain ⟨hR, hEnd⟩ := hstepRest _ hcr hlv'
        refine ⟨⟨hkG, fun _ _ => ?_, hR⟩, hEnd⟩
        rw [htkG]
        trivial
      | push _ _ | pushAny _ _ | pop _ _ | evWait _ =>
        rw [hEqG] at htkG
        rw [htkG] at hAct
        exact False.elim hAct

/-! ## 3. Local Event Oracles & Kernel `decide` Certificates for All 6 Phases -/

private def ladEvFn (par : Nat) (loc : Vec4 Nat) (b : Nat) : Bool :=
  if par = 0 then
    match b with
    | 7 => decide (18 ≤ loc.e0)
    | 3 => decide (35 ≤ loc.e3)
    | 5 => decide (60 ≤ loc.e1)
    | 1 => decide (89 ≤ loc.e3)
    | _ => false
  else
    match b with
    | 8 => decide (18 ≤ loc.e0)
    | 4 => decide (35 ≤ loc.e3)
    | 6 => decide (60 ≤ loc.e1)
    | 2 => decide (89 ≤ loc.e3)
    | _ => false

private def sgEvFn (loc : Vec4 Nat) (b : Nat) : Bool :=
  match b with
  | 8 => decide (loc.e2 < 2)
  | 9 => decide (10 ≤ loc.e2 ∧ loc.e0 < 11)
  | 7 => decide (13 ≤ loc.e0 ∧ loc.e1 < 7)
  | _ => false

private def finStartVec : Vec4 Nat :=
  ⟨x4FinStart 0, x4FinStart 1, x4FinStart 2, x4FinStart 3⟩

private def sg18StartVec : Vec4 Nat :=
  ⟨x4SgPos 0 18, x4SgPos 1 18, x4SgPos 2 18, x4SgPos 3 18⟩

set_option maxRecDepth 2048 in
private theorem initWave_cert :
    checkLocalWave initToks x4EvBit ⟨8, 8, 0, 0⟩ initWave ⟨0, 0, 0, 0⟩ = true ∧
    simWaveLv initToks ⟨8, 8, 0, 0⟩ initWave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    schedProgress initWave ⟨0, 0, 0, 0⟩ = ⟨41, 9, 8, 8⟩ :=
  ⟨by decide, rfl, rfl⟩

set_option maxRecDepth 4096 in
private theorem ladWave_cert0 :
    checkLocalWave (ladTpl 0) (ladEvFn 0) ⟨0, 0, 0, 0⟩ ladWave ⟨0, 0, 0, 0⟩ = true ∧
    simWaveLv (ladTpl 0) ⟨0, 0, 0, 0⟩ ladWave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    schedProgress ladWave ⟨0, 0, 0, 0⟩ = ⟨74, 61, 73, 89⟩ :=
  ⟨by decide, rfl, rfl⟩

set_option maxRecDepth 4096 in
private theorem ladWave_cert1 :
    checkLocalWave (ladTpl 1) (ladEvFn 1) ⟨0, 0, 0, 0⟩ ladWave ⟨0, 0, 0, 0⟩ = true ∧
    simWaveLv (ladTpl 1) ⟨0, 0, 0, 0⟩ ladWave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
  ⟨by decide, rfl⟩

set_option maxRecDepth 2048 in
private theorem finWave_cert :
    checkLocalWave finTpl (fun loc b => x4EvBit (vec4Add finStartVec loc) b)
      ⟨0, 0, 0, 0⟩ finWave ⟨0, 0, 0, 0⟩ = true ∧
    simWaveLv finTpl ⟨0, 0, 0, 0⟩ finWave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 4⟩ ∧
    schedProgress finWave ⟨0, 0, 0, 0⟩ = ⟨34, 38, 16, 16⟩ :=
  ⟨by decide, rfl, rfl⟩

set_option maxRecDepth 2048 in
private theorem sgWave_cert :
    checkLocalWave (sgTpl true) sgEvFn ⟨0, 0, 0, 4⟩ sgWave ⟨0, 0, 0, 0⟩ = true ∧
    simWaveLv (sgTpl true) ⟨0, 0, 0, 4⟩ sgWave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 4⟩ ∧
    schedProgress sgWave ⟨0, 0, 0, 0⟩ = ⟨13, 12, 12, 0⟩ :=
  ⟨by decide, rfl, rfl⟩

set_option maxRecDepth 2048 in
private theorem sg18Wave_cert :
    checkLocalWave (sgTpl false) (fun loc b => x4EvBit (vec4Add sg18StartVec loc) b)
      ⟨0, 0, 0, 4⟩ sg18Wave ⟨0, 0, 0, 0⟩ = true ∧
    simWaveLv (sgTpl false) ⟨0, 0, 0, 4⟩ sg18Wave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ ∧
    schedProgress sg18Wave ⟨0, 0, 0, 0⟩ = ⟨13, 7, 12, 0⟩ :=
  ⟨by decide, rfl, rfl⟩

set_option maxRecDepth 2048 in
private theorem lastWave_cert :
    checkLocalWave lastTpl (fun _ _ => false) ⟨0, 0, 0, 0⟩ lastWave ⟨0, 0, 0, 0⟩ = true ∧
    schedProgress lastWave ⟨0, 0, 0, 0⟩ = ⟨39, 3, 10, 0⟩ :=
  ⟨by decide, rfl⟩

/-! ## 4. Global Lifting Across All 6 Phases -/

private theorem ladTpl_action_mod2 (iter : Nat) (cid : CoreId) (k : Nat)
    (hk1 : k < (ladTpl iter cid).length) (hk2 : k < (ladTpl (iter % 2) cid).length) :
    TokActionEq ((ladTpl iter cid)[k]'hk1) ((ladTpl (iter % 2) cid)[k]'hk2) := by
  have hmod : (iter % 2 = 0) ↔ ((iter % 2) % 2 = 0) := by omega
  have hmasks :
      c0CswapDoneMask iter = c0CswapDoneMask (iter % 2) ∧
      c0X3WaitMask iter = c0X3WaitMask (iter % 2) ∧
      c0BarWaitMask iter = c0BarWaitMask (iter % 2) ∧
      c1CswapWaitMask iter = c1CswapWaitMask (iter % 2) ∧
      c1X3WaitMask iter = c1X3WaitMask (iter % 2) ∧
      c1AaDoneMask iter = c1AaDoneMask (iter % 2) ∧
      c1BarWaitMask iter = c1BarWaitMask (iter % 2) ∧
      c2AaWaitMask iter = c2AaWaitMask (iter % 2) ∧
      c2BarWaitMask iter = c2BarWaitMask (iter % 2) ∧
      c3CswapWaitMask iter = c3CswapWaitMask (iter % 2) ∧
      c3X3DoneMask iter = c3X3DoneMask (iter % 2) ∧
      c3BarrierMask iter = c3BarrierMask (iter % 2) := by
    simp only [c0CswapDoneMask, c0X3WaitMask, c0BarWaitMask, c1CswapWaitMask, c1X3WaitMask,
      c1AaDoneMask, c1BarWaitMask, c2AaWaitMask, c2BarWaitMask, c3CswapWaitMask, c3X3DoneMask,
      c3BarrierMask, hmod, and_self]
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩ := hmasks
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hEq : ladTpl iter 0 = ladTpl (iter % 2) 0 := by
      simp only [ladTpl, ladRoundToks, fid0_val, hm0, hm1, hm2]
    have hget : (ladTpl iter 0)[k]'hk1 = (ladTpl (iter % 2) 0)[k]'hk2 := by simp only [hEq]
    rw [hget]
    cases (ladTpl (iter % 2) 0)[k]'hk2 <;> simp [TokActionEq]
  · have hEq : ladTpl iter 1 = ladTpl (iter % 2) 1 := by
      simp only [ladTpl, ladRoundToks, fid1_val, hm3, hm4, hm5, hm6]
    have hget : (ladTpl iter 1)[k]'hk1 = (ladTpl (iter % 2) 1)[k]'hk2 := by simp only [hEq]
    rw [hget]
    cases (ladTpl (iter % 2) 1)[k]'hk2 <;> simp [TokActionEq]
  · have hEq : ladTpl iter 2 = ladTpl (iter % 2) 2 := by
      simp only [ladTpl, ladRoundToks, fid2_val, hm7, hm8]
    have hget : (ladTpl iter 2)[k]'hk1 = (ladTpl (iter % 2) 2)[k]'hk2 := by simp only [hEq]
    rw [hget]
    cases (ladTpl (iter % 2) 2)[k]'hk2 <;> simp [TokActionEq]
  · let pref3 : Nat → List IoTok := fun p =>
      [.pop 3 0] ++ altPushPop 1 3 0 1 8 ++ [.evWait (c3CswapWaitMask p)] ++
      altPushPop 2 3 9 9 8 ++ [.evSet (c3X3DoneMask p)] ++ popRange 3 17 8 ++
      [.pop 3 25, .push 2 25] ++ altPushPop 2 3 26 26 7 ++ pushRange 2 33 3 ++
      pushRange 0 24 3 ++
      [.pop 1 24, .pop 1 25, .pop 1 26, .pop 1 27, .pop 3 33, .pop 1 28,
       .pop 3 34, .pop 1 29, .pop 3 35, .pop 1 30, .pop 3 36,
       .pop 1 31, .pop 3 37, .pop 1 32, .pop 3 38, .pop 1 33,
       .pop 3 39, .pop 1 34, .pop 3 40, .pop 3 41, .pop 3 42, .pop 3 43]
    have hpreEq : ∀ p, ladTpl p 3 = pref3 p ++ [.evClr (c3ClrMask p), .evSet (c3BarrierMask p)] :=
      fun p => by
        dsimp only [ladTpl, ladRoundToks, pref3]
        simp only [Nat.zero_add, List.append_assoc, List.cons_append, List.nil_append]
    have hlen87 : ∀ p, (pref3 p).length = 87 := fun p => by
      dsimp only [pref3]
      simp [altPushPop, pushRange, popRange]
      decide
    have hprefSame : pref3 iter = pref3 (iter % 2) := by simp only [pref3, hm9, hm10]
    have hk89 : k < 89 := by simpa [ladTpl_len, x4R] using hk1
    have h1' : (ladTpl iter 3)[k]'hk1 =
        (pref3 iter ++ [.evClr (c3ClrMask iter), .evSet (c3BarrierMask iter)])[k]'(by
          rw [← hpreEq iter]; exact hk1) := by simp only [hpreEq]
    have h2' : (ladTpl (iter % 2) 3)[k]'hk2 =
        (pref3 (iter % 2) ++
          [.evClr (c3ClrMask (iter % 2)), .evSet (c3BarrierMask (iter % 2))])[k]'(by
          rw [← hpreEq (iter % 2)]; exact hk2) := by simp only [hpreEq]
    by_cases hlt87 : k < 87
    · have hEq : (ladTpl iter 3)[k]'hk1 = (ladTpl (iter % 2) 3)[k]'hk2 := by
        have hltA : k < (pref3 iter).length := by rw [hlen87]; exact hlt87
        have hltB : k < (pref3 (iter % 2)).length := by rw [hlen87]; exact hlt87
        rw [h1', h2', List.getElem_append_left hltA, List.getElem_append_left hltB]
        simp only [hprefSame]
      rw [hEq]
      cases (ladTpl (iter % 2) 3)[k]'hk2 <;> simp [TokActionEq]
    · by_cases h87 : k = 87
      · subst h87
        have hgeA : (pref3 iter).length ≤ 87 := by rw [hlen87]; exact Nat.le_refl 87
        have hgeB : (pref3 (iter % 2)).length ≤ 87 := by rw [hlen87]; exact Nat.le_refl 87
        rw [h1', h2', List.getElem_append_right hgeA, List.getElem_append_right hgeB]
        simp only [hlen87, Nat.sub_self, List.getElem_cons_zero, TokActionEq]
      · have hk88 : k = 88 := by omega
        subst hk88
        have hgeA : (pref3 iter).length ≤ 88 := by rw [hlen87]; omega
        have hgeB : (pref3 (iter % 2)).length ≤ 88 := by rw [hlen87]; omega
        rw [h1', h2', List.getElem_append_right hgeA, List.getElem_append_right hgeB]
        simp only [hlen87, show 88 - 87 = 1 by decide, List.getElem_cons_succ,
          List.getElem_cons_zero, hm11, TokActionEq]

private theorem tokActionEq_shift_trans {b : Vec4 Nat} {t1 t2 : IoTok}
    (h : TokActionEq t1 t2) : TokActionEq (shiftTok b t1) t2 := by
  cases t1 <;> cases t2 <;> simp [shiftTok, TokActionEq] at h ⊢ <;> exact h

private theorem ladEvFn_sound {r : Nat} (hr : r < 255) (loc : Vec4 Nat) (b : Nat)
    (hloc : ∀ c, loc.get c ≤ x4R c) (hb : b < 11)
    (hev : ladEvFn (r % 2) loc b = true) :
    x4EvBit (vec4Add ⟨x4LadStart 0 r, x4LadStart 1 r, x4LadStart 2 r, x4LadStart 3 r⟩ loc) b =
      true := by
  rcases loc with ⟨e0, e1, e2, e3⟩
  have hle3 : e3 ≤ 89 := hloc 3
  have hs3 : x4LadStart 3 r = 8 + 89 * r := rfl
  have hfin3 : x4FinStart 3 = 8 + 89 * 255 := rfl
  have hge8 : ¬(8 + 89 * r + e3 < 8) := by omega
  by_cases hpar : r % 2 = 0
  · simp only [ladEvFn, hpar, ↓reduceIte] at hev
    match b, hb with
    | 0, _ | 2, _ | 4, _ | 6, _ | 8, _ | 9, _ | 10, _ => cases hev
    | 7, _ =>
      have h18 : 18 ≤ e0 := of_decide_eq_true hev
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h89 : e3 = 89
      · subst h89
        by_cases h254 : r = 254
        · subst h254
          have hlt0 : x4LadStart 0 254 + e0 < x4FinStart 0 + 17 := by
            have := hloc 0
            change e0 ≤ 74 at this
            simp [x4FinStart, x4LadStart, x4L, x4R]
            omega
          have hltSg : x4LadStart 0 254 + e0 < x4SgStart 0 := by
            have := hloc 0
            change e0 ≤ 74 at this
            simp [x4SgStart, x4FinStart, x4LadStart, x4L, x4R, x4FinLen]
            omega
          simp only [show ¬(8 + 89 * 254 + 89 < 8 + 89 * 255) by decide, ↓reduceIte, hltSg,
            hlt0, decide_true]
        · have hlt : 8 + 89 * r + 89 < 8 + 89 * 255 := by omega
          simp only [hlt, ↓reduceIte, show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
            show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
          exact decide_eq_true (Or.inr ⟨by omega, by decide⟩)
      · have hlt : 8 + 89 * r + e3 < 8 + 89 * 255 := by omega
        simp only [hlt, ↓reduceIte, show (8 + 89 * r + e3 - 8) / 89 = r by omega,
          show (8 + 89 * r + e3 - 8) % 89 = e3 by omega]
        exact decide_eq_true (Or.inl ⟨hpar, by omega⟩)
    | 3, _ =>
      have h35 : 35 ≤ e3 := of_decide_eq_true hev
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h89 : e3 = 89
      · subst h89
        by_cases h254 : r = 254
        · subst h254
          simp
        · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + 89) by omega, ↓reduceIte,
            show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
            show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
          exact decide_eq_true (Or.inr ⟨by omega, by decide⟩)
      · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + e3) by omega, ↓reduceIte,
          show (8 + 89 * r + e3 - 8) / 89 = r by omega,
          show (8 + 89 * r + e3 - 8) % 89 = e3 by omega]
        exact decide_eq_true (Or.inl ⟨hpar, h35⟩)
    | 5, _ =>
      have h60 : 60 ≤ e1 := of_decide_eq_true hev
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h89 : e3 = 89
      · subst h89
        by_cases h254 : r = 254
        · subst h254
          simp
        · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + 89) by omega, ↓reduceIte,
            show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
            show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
          exact decide_eq_true (Or.inr ⟨by omega, by decide⟩)
      · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + e3) by omega, ↓reduceIte,
          show (8 + 89 * r + e3 - 8) / 89 = r by omega,
          show (8 + 89 * r + e3 - 8) % 89 = e3 by omega]
        exact decide_eq_true (Or.inl ⟨hpar, by omega⟩)
    | 1, _ =>
      have h89 : e3 = 89 := by
        have := of_decide_eq_true hev
        omega
      subst h89
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h254 : r = 254
      · subst h254
        simp
      · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + 89) by omega, ↓reduceIte,
          show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
          show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
        exact decide_eq_true ⟨by omega, by decide⟩
  · have hpar1 : r % 2 = 1 := by omega
    have hr254 : r < 254 := by omega
    simp only [ladEvFn, hpar, ↓reduceIte] at hev
    match b, hb with
    | 0, _ | 1, _ | 3, _ | 5, _ | 7, _ | 9, _ | 10, _ => cases hev
    | 8, _ =>
      have h18 : 18 ≤ e0 := of_decide_eq_true hev
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h89 : e3 = 89
      · subst h89
        have hlt : 8 + 89 * r + 89 < 8 + 89 * 255 := by omega
        simp only [hlt, ↓reduceIte, show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
          show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
        exact decide_eq_true (Or.inr ⟨by omega, by omega, by decide⟩)
      · have hlt : 8 + 89 * r + e3 < 8 + 89 * 255 := by omega
        simp only [hlt, ↓reduceIte, show (8 + 89 * r + e3 - 8) / 89 = r by omega,
          show (8 + 89 * r + e3 - 8) % 89 = e3 by omega]
        exact decide_eq_true (Or.inl ⟨hpar1, by omega⟩)
    | 4, _ =>
      have h35 : 35 ≤ e3 := of_decide_eq_true hev
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h89 : e3 = 89
      · subst h89
        simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + 89) by omega, ↓reduceIte,
          show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
          show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
        exact decide_eq_true (Or.inr ⟨by omega, by omega, by decide⟩)
      · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + e3) by omega, ↓reduceIte,
          show (8 + 89 * r + e3 - 8) / 89 = r by omega,
          show (8 + 89 * r + e3 - 8) % 89 = e3 by omega]
        exact decide_eq_true (Or.inl ⟨hpar1, h35⟩)
    | 6, _ =>
      have h60 : 60 ≤ e1 := of_decide_eq_true hev
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte]
      by_cases h89 : e3 = 89
      · subst h89
        simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + 89) by omega, ↓reduceIte,
          show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
          show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
        exact decide_eq_true (Or.inr ⟨by omega, by omega, by decide⟩)
      · simp only [show ¬(8 + 89 * 255 ≤ 8 + 89 * r + e3) by omega, ↓reduceIte,
          show (8 + 89 * r + e3 - 8) / 89 = r by omega,
          show (8 + 89 * r + e3 - 8) % 89 = e3 by omega]
        exact decide_eq_true (Or.inl ⟨hpar1, by omega⟩)
    | 2, _ =>
      have h89 : e3 = 89 := by
        have := of_decide_eq_true hev
        omega
      subst h89
      dsimp only [x4EvBit, vec4Add]
      rw [hs3, hfin3]
      simp only [hge8, ↓reduceIte, show ¬(8 + 89 * 255 ≤ 8 + 89 * r + 89) by omega,
        show (8 + 89 * r + 89 - 8) / 89 = r + 1 by omega,
        show (8 + 89 * r + 89 - 8) % 89 = 0 by omega]
      exact decide_eq_true ⟨by omega, by omega, by decide⟩

private theorem sgEvFn_sound {r : Nat} (hr : r < 18) (loc : Vec4 Nat) (b : Nat)
    (hloc : ∀ c, loc.get c ≤ (sgTpl true c).length) (hb : b < 11)
    (hev : sgEvFn loc b = true) :
    x4EvBit (vec4Add ⟨x4SgPos 0 r, x4SgPos 1 r, x4SgPos 2 r, x4SgPos 3 r⟩ loc) b = true := by
  rcases loc with ⟨e0, e1, e2, e3⟩
  have h0le : e0 ≤ 13 := hloc 0
  have h1le : e1 ≤ 12 := hloc 1
  have h2le : e2 ≤ 12 := hloc 2
  have h3eq : e3 = 0 := by have := hloc 3; change e3 ≤ 0 at this; omega
  have hs0 : x4SgPos 0 r = x4SgStart 0 + 13 * r := by unfold x4SgPos x4SgR; simp [Nat.mul_comm]
  have hs1 : x4SgPos 1 r = x4SgStart 1 + 12 * r := by unfold x4SgPos x4SgR; simp [Nat.mul_comm]
  have hs2 : x4SgPos 2 r = x4SgStart 2 + 12 * r := by unfold x4SgPos x4SgR; simp [Nat.mul_comm]
  have hs3 : x4SgPos 3 r = x4FinStart 3 + 16 := by
    simp [x4SgPos, x4SgStart, x4SgR, x4FinLen]
  match b, hb with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 10, _ => cases hev
  | 8, _ =>
    dsimp only [sgEvFn] at hev
    have h2lt : e2 < 2 := of_decide_eq_true hev
    dsimp only [x4EvBit, vec4Add]
    rw [hs1, hs2, hs3]
    have hge8 : ¬(x4FinStart 3 + 16 + e3 < 8) := by omega
    have hgeF : ¬(x4FinStart 3 + 16 + e3 < x4FinStart 3) := by omega
    have h1ge : ¬(x4SgStart 1 + 12 * r + e1 < x4SgStart 1) := by omega
    have h2ge : ¬(x4SgStart 2 + 12 * r + e2 < x4SgStart 2) := by omega
    have h2ltL : ¬(x4LastStart 2 ≤ x4SgStart 2 + 12 * r + e2) := by
      have : x4LastStart 2 = x4SgStart 2 + 12 * 19 := by decide
      omega
    simp only [hge8, hgeF, h1ge, h2ge, h2ltL, ↓reduceIte]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hc2 : (12 * r + e2) / 12 = r ∧ (12 * r + e2) % 12 = e2 := by omega
    rw [hc2.1, hc2.2]
    simp only [show ¬(2 ≤ e2) by omega, ↓reduceIte, Nat.add_zero]
    by_cases h18 : x4SgStart 1 + 18 * 12 ≤ x4SgStart 1 + (12 * r + e1)
    · simp only [h18, ↓reduceIte]
      exact decide_eq_true (by omega)
    · simp only [h18, ↓reduceIte]
      have : r ≤ (12 * r + e1) / 12 := by omega
      exact decide_eq_true (by omega)
  | 9, _ =>
    dsimp only [sgEvFn] at hev
    have ⟨h2ge10, h0lt11⟩ := of_decide_eq_true hev
    dsimp only [x4EvBit, vec4Add]
    rw [hs0, hs2]
    have h0ge : ¬(x4SgStart 0 + 13 * r + e0 < x4SgStart 0) := by omega
    have h2ge : ¬(x4SgStart 2 + 12 * r + e2 < x4SgStart 2) := by omega
    have h0ltL : ¬(x4LastStart 0 ≤ x4SgStart 0 + 13 * r + e0) := by
      have : x4LastStart 0 = x4SgStart 0 + 13 * 19 := by decide
      omega
    have h2ltL : ¬(x4LastStart 2 ≤ x4SgStart 2 + 12 * r + e2) := by
      have : x4LastStart 2 = x4SgStart 2 + 12 * 19 := by decide
      omega
    simp only [h0ge, h2ge, h0ltL, h2ltL, ↓reduceIte]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hc0 : (13 * r + e0) / 13 = r ∧ (13 * r + e0) % 13 = e0 := by omega
    rw [hc0.1, hc0.2]
    simp only [show ¬(11 ≤ e0) by omega, ↓reduceIte, Nat.add_zero]
    by_cases h12 : e2 = 12
    · subst h12
      have : (12 * r + 12) / 12 = r + 1 := by omega
      rw [this]
      exact decide_eq_true (by omega)
    · have hc2 : (12 * r + e2) / 12 = r ∧ (12 * r + e2) % 12 = e2 := by omega
      rw [hc2.1, hc2.2]
      simp only [h2ge10, ↓reduceIte]
      exact decide_eq_true (by omega)
  | 7, _ =>
    dsimp only [sgEvFn] at hev
    have ⟨h0ge13, h1lt7⟩ := of_decide_eq_true hev
    have h0eq : e0 = 13 := by omega
    subst h0eq
    dsimp only [x4EvBit, vec4Add]
    rw [hs0, hs1, hs3]
    have hge8 : ¬(x4FinStart 3 + 16 + e3 < 8) := by omega
    have hgeF : ¬(x4FinStart 3 + 16 + e3 < x4FinStart 3) := by omega
    have h0ge : ¬(x4SgStart 0 + 13 * r + 13 < x4SgStart 0) := by omega
    have h1ge : ¬(x4SgStart 1 + 12 * r + e1 < x4SgStart 1) := by omega
    have h1ltL : ¬(x4LastStart 1 ≤ x4SgStart 1 + 12 * r + e1) := by
      have : x4LastStart 1 = x4SgStart 1 + 12 * 18 + 7 := by decide
      omega
    simp only [hge8, hgeF, h0ge, h1ge, h1ltL, ↓reduceIte]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    have hc1 : (12 * r + e1) / 12 = r ∧ (12 * r + e1) % 12 = e1 := by omega
    have hc0 : (13 * r + 13) / 13 = r + 1 := by omega
    rw [hc1.1, hc1.2, hc0]
    simp only [show ¬(7 ≤ e1) by omega, ↓reduceIte, Nat.add_zero]
    exact decide_eq_true (by omega)

private theorem ladLoop_wave_sound :
    ∀ n : Nat, n ≤ 255 →
      (∀ f,
        totPop x4Toks ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ f ≤
          totPush x4InitFifoLens x4Toks
            ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ f ∧
        totPush x4InitFifoLens x4Toks
            ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ f -
          totPop x4Toks ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ f = 0) →
      TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder (List.replicate n ladWave).flatten
        ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ ∧
      schedProgress (List.replicate n ladWave).flatten
        ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ =
        ⟨x4LadStart 0 n, x4LadStart 1 n, x4LadStart 2 n, x4LadStart 3 n⟩ ∧
      (∀ f,
        totPop x4Toks ⟨x4LadStart 0 n, x4LadStart 1 n, x4LadStart 2 n, x4LadStart 3 n⟩ f ≤
          totPush x4InitFifoLens x4Toks
            ⟨x4LadStart 0 n, x4LadStart 1 n, x4LadStart 2 n, x4LadStart 3 n⟩ f ∧
        totPush x4InitFifoLens x4Toks
            ⟨x4LadStart 0 n, x4LadStart 1 n, x4LadStart 2 n, x4LadStart 3 n⟩ f -
          totPop x4Toks ⟨x4LadStart 0 n, x4LadStart 1 n, x4LadStart 2 n, x4LadStart 3 n⟩ f =
            0) := by
  intro n
  induction n with
  | zero =>
    intro _ hLv0
    exact ⟨trivial, rfl, hLv0⟩
  | succ m ih =>
    intro hle hLv0
    obtain ⟨hPrefW, hPrefP, hPrefLv⟩ := ih (by omega) hLv0
    let sM : Vec4 Nat := ⟨x4LadStart 0 m, x4LadStart 1 m, x4LadStart 2 m, x4LadStart 3 m⟩
    let sM1 : Vec4 Nat :=
      ⟨x4LadStart 0 (m + 1), x4LadStart 1 (m + 1), x4LadStart 2 (m + 1), x4LadStart 3 (m + 1)⟩
    have hsM : ∀ c, sM.get c = x4LadStart c m := fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
    have hProg1 : schedProgress ladWave sM = sM1 := by
      rw [← vec4Add_zero sM, schedProgress_vec4Add, ladWave_cert0.2.2]
      dsimp only [sM, sM1, vec4Add]
      simp only [x4LadStart, x4R, Nat.mul_succ]
      congr 1 <;> omega
    have hStep : TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder ladWave sM ∧
        (∀ f, totPop x4Toks sM1 f ≤ totPush x4InitFifoLens x4Toks sM1 f ∧
          totPush x4InitFifoLens x4Toks sM1 f - totPop x4Toks sM1 f = 0) := by
      have hchk : checkLocalWave (ladTpl (m % 2)) (ladEvFn (m % 2)) ⟨0, 0, 0, 0⟩ ladWave
            ⟨0, 0, 0, 0⟩ = true := by
        by_cases hp : m % 2 = 0
        · rw [hp]; exact ladWave_cert0.1
        · have hp1 : m % 2 = 1 := by omega
          rw [hp1]; exact ladWave_cert1.1
      have hsim : simWaveLv (ladTpl (m % 2)) ⟨0, 0, 0, 0⟩ ladWave ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
        by_cases hp : m % 2 = 0
        · rw [hp]; exact ladWave_cert0.2.1
        · have hp1 : m % 2 = 1 := by omega
          rw [hp1]; exact ladWave_cert1.2
      have hres := checkLocalWave_sound (s := sM) hchk
        (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
        (fun cid k hkW => by
          have hkR : k < x4R cid := by rwa [ladTpl_len] at hkW
          have hkG : sM.get cid + k < (x4Toks cid).length := by
            rw [hsM, x4Toks_length]
            rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
              (simp [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinStart, x4LadStart, x4L, x4R]
                at hkR ⊢; omega)
          refine ⟨hkG, ?_⟩
          have h1 : (x4Toks cid)[sM.get cid + k]'hkG =
              (x4Toks cid)[x4LadStart cid m + k]'(by simpa [hsM] using hkG) := by
            simp only [hsM]
          rw [h1, x4Toks_getElem_lad cid (by omega) hkR _]
          have hparEq : (254 - m) % 2 = m % 2 := by omega
          have hAct := ladTpl_action_mod2 (254 - m) cid k (by rw [ladTpl_len]; exact hkR)
            (by rw [ladTpl_len]; exact hkR)
          rw [hparEq] at hAct
          exact tokActionEq_shift_trans hAct)
        (fun loc' b hle' hb hev =>
          ladEvFn_sound (by omega) loc' b (fun c => by simpa [ladTpl_len] using hle' c) hb hev)
        (fun f => by
          rw [vec4Add_zero]
          have h0 := hPrefLv f
          have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get f = 0 := by
            rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
          simpa [hz] using h0)
      rw [vec4Add_zero, hProg1, hsim] at hres
      refine ⟨hres.1, fun f => ?_⟩
      have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get f = 0 := by
        rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
      simpa [hz] using hres.2 f
    have hrep : (List.replicate (m + 1) ladWave).flatten =
        (List.replicate m ladWave).flatten ++ ladWave := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    rw [hrep]
    exact ⟨tokWaveUnblocked_append hPrefW (hPrefP ▸ hStep.1),
      by rw [schedProgress_append', hPrefP, hProg1], hStep.2⟩

private theorem sgLoop_wave_sound :
    ∀ n : Nat, n ≤ 18 →
      (∀ f,
        totPop x4Toks ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ f ≤
          totPush x4InitFifoLens x4Toks ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ f ∧
        totPush x4InitFifoLens x4Toks ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ f -
          totPop x4Toks ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ f =
          (⟨0, 0, 0, 4⟩ : Vec4 Nat).get f) →
      TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder (List.replicate n sgWave).flatten
        ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ ∧
      schedProgress (List.replicate n sgWave).flatten
        ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ =
        ⟨x4SgPos 0 n, x4SgPos 1 n, x4SgPos 2 n, x4SgPos 3 n⟩ ∧
      (∀ f,
        totPop x4Toks ⟨x4SgPos 0 n, x4SgPos 1 n, x4SgPos 2 n, x4SgPos 3 n⟩ f ≤
          totPush x4InitFifoLens x4Toks ⟨x4SgPos 0 n, x4SgPos 1 n, x4SgPos 2 n, x4SgPos 3 n⟩ f ∧
        totPush x4InitFifoLens x4Toks ⟨x4SgPos 0 n, x4SgPos 1 n, x4SgPos 2 n, x4SgPos 3 n⟩ f -
          totPop x4Toks ⟨x4SgPos 0 n, x4SgPos 1 n, x4SgPos 2 n, x4SgPos 3 n⟩ f =
          (⟨0, 0, 0, 4⟩ : Vec4 Nat).get f) := by
  intro n
  induction n with
  | zero =>
    intro _ hLv0
    exact ⟨trivial, rfl, hLv0⟩
  | succ m ih =>
    intro hle hLv0
    obtain ⟨hPrefW, hPrefP, hPrefLv⟩ := ih (by omega) hLv0
    let sM : Vec4 Nat := ⟨x4SgPos 0 m, x4SgPos 1 m, x4SgPos 2 m, x4SgPos 3 m⟩
    let sM1 : Vec4 Nat :=
      ⟨x4SgPos 0 (m + 1), x4SgPos 1 (m + 1), x4SgPos 2 (m + 1), x4SgPos 3 (m + 1)⟩
    have hsM : ∀ c, sM.get c = x4SgPos c m := fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
    have hProg1 : schedProgress sgWave sM = sM1 := by
      rw [← vec4Add_zero sM, schedProgress_vec4Add, sgWave_cert.2.2]
      dsimp only [sM, sM1, vec4Add]
      simp only [x4SgPos, x4SgR, Nat.mul_succ]
      congr 1 <;> omega
    have hres := checkLocalWave_sound (s := sM) sgWave_cert.1
      (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
      (fun cid k hkW => by
        have hlenT : (sgTpl true cid).length = x4SgR cid := by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
        have hkR : k < (sgRoundToks m cid).length := by
          rw [sgRoundToks_len, ite_eq_left (by omega)]
          omega
        have hkG : sM.get cid + k < (x4Toks cid).length := by
          rw [hsM, x4Toks_length]
          rw [hlenT] at hkW
          rcases fin4_cases cid with rfl | rfl | rfl | rfl
          · simp [x4TotLen, x4LastStart, x4LastLen, x4SgPos, x4SgR] at hkW ⊢; omega
          · simp [x4TotLen, x4LastStart, x4LastLen, x4SgPos, x4SgR] at hkW ⊢; omega
          · simp [x4TotLen, x4LastStart, x4LastLen, x4SgPos, x4SgR] at hkW ⊢; omega
          · simp [x4SgR] at hkW
        refine ⟨hkG, ?_⟩
        have h1 : (x4Toks cid)[sM.get cid + k]'hkG =
            (x4Toks cid)[x4SgPos cid m + k]'(by simpa [hsM] using hkG) := by
          simp only [hsM]
        rw [h1, x4Toks_getElem_sg cid (by omega) hkR _]
        simp only [show decide (m < 18) = true by simp [show m < 18 by omega]]
        exact tokActionEq_shift _ _)
      (fun loc' b hle' hb hev => sgEvFn_sound (by omega) loc' b hle' hb hev)
      (fun f => by rw [vec4Add_zero]; exact hPrefLv f)
    rw [vec4Add_zero, hProg1, sgWave_cert.2.1] at hres
    have hrep : (List.replicate (m + 1) sgWave).flatten =
        (List.replicate m sgWave).flatten ++ sgWave := by
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    rw [hrep]
    exact ⟨tokWaveUnblocked_append hPrefW (hPrefP ▸ hres.1),
      by rw [schedProgress_append', hPrefP, hProg1], hres.2⟩

public section

/-- Complete IO wave `x4IoWave` is unblocked at every one of its 76,655 steps under `x4TokOrder`. -/
theorem x4IoWave_unblocked :
    TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder x4IoWave ⟨0, 0, 0, 0⟩ := by
  have hLv0 : ∀ f,
      totPop x4Toks ⟨0, 0, 0, 0⟩ f ≤ totPush x4InitFifoLens x4Toks ⟨0, 0, 0, 0⟩ f ∧
      totPush x4InitFifoLens x4Toks ⟨0, 0, 0, 0⟩ f - totPop x4Toks ⟨0, 0, 0, 0⟩ f =
        (⟨8, 8, 0, 0⟩ : Vec4 Nat).get f := fun f => by
    simp only [totPush, totPop, Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val,
      List.take_zero, countTokPush, countTokPop, Nat.add_zero]
    rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
  -- Phase 1: Init (`⟨0,0,0,0⟩ → x4LadStart 0`)
  have hP1 := checkLocalWave_sound (s := ⟨0, 0, 0, 0⟩) initWave_cert.1
    (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
    (fun cid k hkW => by
      have hkL : k < x4L cid := by rwa [initToks_len] at hkW
      have hkG : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid + k < (x4Toks cid).length := by
        rw [x4Toks_length]
        have hle : x4L cid ≤ x4TotLen cid := by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
        have hz0 : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid = 0 := by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
        omega
      refine ⟨hkG, ?_⟩
      have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get cid + k = k := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> simp [Vec4.get]
      have hcongr : ∀ {α : Type} (l : List α) {i j : Nat} (h : i = j) (hi : i < l.length),
          l[i]'hi = l[j]'(h ▸ hi) := by
        intro _ _ _ _ h _
        subst h
        rfl
      have h1 := hcongr (x4Toks cid) hz hkG
      rw [h1, x4Toks_getElem_init cid hkL _]
      cases (initToks cid)[k]'hkW <;> simp [TokActionEq])
    (fun loc' b _ _ hev => by
      have h0 : vec4Add ⟨0, 0, 0, 0⟩ loc' = loc' := by
        rcases loc' with ⟨_, _, _, _⟩
        simp [vec4Add]
      rw [h0]; exact hev)
    (fun f => by rw [vec4Add_zero]; exact hLv0 f)
  have hProg1 : schedProgress initWave ⟨0, 0, 0, 0⟩ =
      ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ := initWave_cert.2.2
  rw [vec4Add_zero, hProg1, initWave_cert.2.1] at hP1
  -- Phase 2: 255 Ladder rounds (`x4LadStart 0 → x4FinStart`)
  obtain ⟨hP2W, hP2P, hP2Lv⟩ := ladLoop_wave_sound 255 (Nat.le_refl 255) fun f => by
    have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get f = 0 := by
      rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
    simpa [hz] using hP1.2 f
  have hFinEq : (⟨x4LadStart 0 255, x4LadStart 1 255, x4LadStart 2 255, x4LadStart 3 255⟩ :
      Vec4 Nat) = finStartVec := rfl
  rw [hFinEq] at hP2P hP2Lv
  -- Phase 3: FinInit (`x4FinStart → x4SgStart`)
  have hP3 := checkLocalWave_sound (s := finStartVec) finWave_cert.1
    (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
    (fun cid k hkW => by
      have hkF : k < x4FinLen cid := by
        have : (finTpl cid).length = x4FinLen cid := by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
        omega
      have hs : finStartVec.get cid = x4FinStart cid := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      have hkG : finStartVec.get cid + k < (x4Toks cid).length := by
        rw [hs, x4Toks_length]
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
          (simp [x4TotLen, x4LastStart, x4LastLen, x4SgStart, x4FinStart, x4FinLen] at hkF ⊢; omega)
      refine ⟨hkG, ?_⟩
      have h1 : (x4Toks cid)[finStartVec.get cid + k]'hkG =
          (x4Toks cid)[x4FinStart cid + k]'(by simpa [hs] using hkG) := by simp only [hs]
      rw [h1, x4Toks_getElem_fin cid hkF _]
      exact tokActionEq_shift _ _)
    (fun _ _ _ _ hev => hev)
    (fun f => by
      rw [vec4Add_zero]
      have hz : (⟨0, 0, 0, 0⟩ : Vec4 Nat).get f = 0 := by
        rcases fin4_cases f with rfl | rfl | rfl | rfl <;> rfl
      simpa [hz] using hP2Lv f)
  have hProg3 : schedProgress finWave finStartVec =
      ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ := by
    rw [← vec4Add_zero finStartVec, schedProgress_vec4Add, finWave_cert.2.2]
    rfl
  rw [vec4Add_zero, hProg3, finWave_cert.2.1] at hP3
  -- Phase 4: 18 interior SafeGCD rounds (`x4SgPos 0 → x4SgPos 18`)
  obtain ⟨hP4W, hP4P, hP4Lv⟩ := sgLoop_wave_sound 18 (Nat.le_refl 18) hP3.2
  have hSg18Eq : (⟨x4SgPos 0 18, x4SgPos 1 18, x4SgPos 2 18, x4SgPos 3 18⟩ : Vec4 Nat) =
      sg18StartVec := rfl
  rw [hSg18Eq] at hP4P hP4Lv
  -- Phase 5: SafeGCD round 18 (`x4SgPos 18 → x4LastStart`)
  have hP5 := checkLocalWave_sound (s := sg18StartVec) sg18Wave_cert.1
    (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
    (fun cid k hkW => by
      have hkR : k < (sgRoundToks 18 cid).length := by
        rw [sgRoundToks_eq_shift, List.length_map]; exact hkW
      have hs : sg18StartVec.get cid = x4SgPos cid 18 := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      have hkG : sg18StartVec.get cid + k < (x4Toks cid).length := by
        rw [hs, x4Toks_length]
        rcases fin4_cases cid with rfl | rfl | rfl | rfl
        · have : (sgTpl false 0).length = 13 := rfl
          simp [x4TotLen, x4LastStart, x4LastLen, x4SgPos, x4SgR]; omega
        · have : (sgTpl false 1).length = 7 := rfl
          simp [x4TotLen, x4LastStart, x4LastLen, x4SgPos, x4SgR]; omega
        · have : (sgTpl false 2).length = 12 := rfl
          simp [x4TotLen, x4LastStart, x4LastLen, x4SgPos, x4SgR]; omega
        · simp [sgTpl] at hkW
      refine ⟨hkG, ?_⟩
      have h1 : (x4Toks cid)[sg18StartVec.get cid + k]'hkG =
          (x4Toks cid)[x4SgPos cid 18 + k]'(by simpa [hs] using hkG) := by simp only [hs]
      rw [h1, x4Toks_getElem_sg cid (r := 18) (by decide) hkR _]
      exact tokActionEq_shift _ _)
    (fun _ _ _ _ hev => hev)
    (fun f => by rw [vec4Add_zero]; exact hP4Lv f)
  let lastStartVec : Vec4 Nat := ⟨x4LastStart 0, x4LastStart 1, x4LastStart 2, x4LastStart 3⟩
  have hProg5 : schedProgress sg18Wave sg18StartVec = lastStartVec := by
    rw [← vec4Add_zero sg18StartVec, schedProgress_vec4Add, sg18Wave_cert.2.2]
    rfl
  rw [vec4Add_zero, hProg5, sg18Wave_cert.2.1] at hP5
  -- Phase 6: SgLast (`x4LastStart → x4TotLen`)
  have hP6 := checkLocalWave_sound (s := lastStartVec) lastWave_cert.1
    (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _)
    (fun cid k hkW => by
      have hkL : k < x4LastLen cid := by
        have : (lastTpl cid).length = x4LastLen cid := by
          rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
        omega
      have hs : lastStartVec.get cid = x4LastStart cid := by
        rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> rfl
      have hkG : lastStartVec.get cid + k < (x4Toks cid).length := by
        rw [hs, x4Toks_length]
        unfold x4TotLen; omega
      refine ⟨hkG, ?_⟩
      have h1 : (x4Toks cid)[lastStartVec.get cid + k]'hkG =
          (x4Toks cid)[x4LastStart cid + k]'(by simpa [hs] using hkG) := by simp only [hs]
      rw [h1, x4Toks_getElem_last cid hkL _]
      exact tokActionEq_shift _ _)
    (fun _ _ _ _ hev => by cases hev)
    (fun f => by rw [vec4Add_zero]; exact hP5.2 f)
  rw [vec4Add_zero] at hP6
  -- Chain all 6 phases
  unfold x4IoWave
  refine tokWaveUnblocked_append
    (tokWaveUnblocked_append
      (tokWaveUnblocked_append
        (tokWaveUnblocked_append
          (tokWaveUnblocked_append hP1.1 (hProg1 ▸ hP2W))
          (by rw [schedProgress_append', hProg1, hP2P]; exact hP3.1))
        (by rw [schedProgress_append', schedProgress_append', hProg1, hP2P, hProg3]; exact hP4W))
      (by
        rw [schedProgress_append', schedProgress_append', schedProgress_append',
          hProg1, hP2P, hProg3, hP4P]
        exact hP5.1))
    (by
      rw [schedProgress_append', schedProgress_append', schedProgress_append',
        schedProgress_append', hProg1, hP2P, hProg3, hP4P, hProg5]
      exact hP6.1)

/-- Executing `x4IoWave` from `⟨0, 0, 0, 0⟩` advances all 4 cores to `x4TotLen`. -/
theorem x4IoWave_progress :
    schedProgress x4IoWave ⟨0, 0, 0, 0⟩ =
      ⟨x4TotLen 0, x4TotLen 1, x4TotLen 2, x4TotLen 3⟩ := by
  have hLadP : ∀ n : Nat,
      schedProgress (List.replicate n ladWave).flatten
          ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ =
        ⟨x4LadStart 0 n, x4LadStart 1 n, x4LadStart 2 n, x4LadStart 3 n⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
        schedProgress_append', ih, ← vec4Add_zero ⟨x4LadStart 0 m, _, _, _⟩,
        schedProgress_vec4Add, ladWave_cert0.2.2]
      dsimp only [vec4Add]
      simp only [x4LadStart, x4R, Nat.mul_succ]
      congr 1 <;> omega
  have hProg3 : schedProgress finWave finStartVec =
      ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ := by
    rw [← vec4Add_zero finStartVec, schedProgress_vec4Add, finWave_cert.2.2]
    rfl
  have hLv4 : ∀ n : Nat,
      schedProgress (List.replicate n sgWave).flatten
          ⟨x4SgPos 0 0, x4SgPos 1 0, x4SgPos 2 0, x4SgPos 3 0⟩ =
        ⟨x4SgPos 0 n, x4SgPos 1 n, x4SgPos 2 n, x4SgPos 3 n⟩ := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
        schedProgress_append', ih, ← vec4Add_zero ⟨x4SgPos 0 m, _, _, _⟩,
        schedProgress_vec4Add, sgWave_cert.2.2]
      dsimp only [vec4Add]
      simp only [x4SgPos, x4SgR, Nat.mul_succ]
      congr 1 <;> omega
  have hProg5 : schedProgress sg18Wave sg18StartVec =
      ⟨x4LastStart 0, x4LastStart 1, x4LastStart 2, x4LastStart 3⟩ := by
    rw [← vec4Add_zero sg18StartVec, schedProgress_vec4Add, sg18Wave_cert.2.2]
    rfl
  have hProg6 : schedProgress lastWave
        ⟨x4LastStart 0, x4LastStart 1, x4LastStart 2, x4LastStart 3⟩ =
      ⟨x4TotLen 0, x4TotLen 1, x4TotLen 2, x4TotLen 3⟩ := by
    rw [← vec4Add_zero ⟨x4LastStart 0, _, _, _⟩, schedProgress_vec4Add, lastWave_cert.2]
    rfl
  unfold x4IoWave
  rw [schedProgress_append', schedProgress_append', schedProgress_append',
    schedProgress_append', schedProgress_append']
  change schedProgress lastWave (schedProgress sg18Wave (schedProgress (List.replicate 18
    sgWave).flatten
    (schedProgress finWave (schedProgress (List.replicate 255 ladWave).flatten
      (schedProgress initWave ⟨0, 0, 0, 0⟩))))) = _
  rw [show schedProgress initWave ⟨0, 0, 0, 0⟩ =
      ⟨x4LadStart 0 0, x4LadStart 1 0, x4LadStart 2 0, x4LadStart 3 0⟩ from initWave_cert.2.2,
    hLadP 255]
  change schedProgress lastWave (schedProgress sg18Wave (schedProgress (List.replicate 18
    sgWave).flatten
    (schedProgress finWave finStartVec))) = _
  rw [hProg3, hLv4 18]
  change schedProgress lastWave (schedProgress sg18Wave sg18StartVec) = _
  rw [hProg5, hProg6]

end

/-! ## 6. Decidable-Certified Arbitrary-Interleaving Kahn Progress (`x4_kahn_progress`) -/

private theorem countTokPush_take_mono (f : FifoId) (ts : List IoTok) {a b : Nat} (h : a ≤ b) :
    countTokPush f (ts.take a) ≤ countTokPush f (ts.take b) := by
  induction ts generalizing a b with
  | nil => simp [countTokPush]
  | cons t rest ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have h' := ih (a := a') (b := b') (by omega)
        cases t <;> simp only [List.take_succ_cons, countTokPush]
        all_goals first | exact h' | (split <;> omega)

private theorem countTokPop_take_mono (f : FifoId) (ts : List IoTok) {a b : Nat} (h : a ≤ b) :
    countTokPop f (ts.take a) ≤ countTokPop f (ts.take b) := by
  induction ts generalizing a b with
  | nil => simp [countTokPop]
  | cons t rest ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have h' := ih (a := a') (b := b') (by omega)
        cases t <;> simp only [List.take_succ_cons, countTokPop]
        all_goals first | exact h' | (split <;> omega)

private theorem totPush_mono {p q : Vec4 Nat} (hle : ∀ c, p.get c ≤ q.get c) (f : FifoId) :
    totPush x4InitFifoLens x4Toks p f ≤ totPush x4InitFifoLens x4Toks q f := by
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases q with ⟨q0, q1, q2, q3⟩
  have h0 := countTokPush_take_mono f (x4Toks 0) (hle 0)
  have h1 := countTokPush_take_mono f (x4Toks 1) (hle 1)
  have h2 := countTokPush_take_mono f (x4Toks 2) (hle 2)
  have h3 := countTokPush_take_mono f (x4Toks 3) (hle 3)
  simp only [totPush, Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at h0 h1 h2 h3 ⊢
  omega

private theorem totPop_mono {p q : Vec4 Nat} (hle : ∀ c, p.get c ≤ q.get c) (f : FifoId) :
    totPop x4Toks p f ≤ totPop x4Toks q f := by
  rcases p with ⟨p0, p1, p2, p3⟩
  rcases q with ⟨q0, q1, q2, q3⟩
  have h0 := countTokPop_take_mono f (x4Toks 0) (hle 0)
  have h1 := countTokPop_take_mono f (x4Toks 1) (hle 1)
  have h2 := countTokPop_take_mono f (x4Toks 2) (hle 2)
  have h3 := countTokPop_take_mono f (x4Toks 3) (hle 3)
  simp only [totPop, Vec4.get, fid0_val, fid1_val, fid2_val, fid3_val] at h0 h1 h2 h3 ⊢
  omega

private theorem x4_wave_frontier (w : List CoreId) (p0 q : Vec4 Nat) (ev0 : BitVec 24)
    (hinv0 : X4OrdInv p0 ev0)
    (hcap0 : ∀ f, totPop x4Toks p0 f ≤ totPush x4InitFifoLens x4Toks p0 f ∧
      totPush x4InitFifoLens x4Toks p0 f - totPop x4Toks p0 f ≤ bioFifoDepth)
    (hunb : TokWaveUnblocked x4InitFifoLens x4Toks x4TokOrder w p0)
    (hle : ∀ c, p0.get c ≤ q.get c)
    (hnot : ¬(∀ c, (schedProgress w p0).get c ≤ q.get c)) :
    ∃ (p : Vec4 Nat) (ev : BitVec 24) (cid : CoreId) (hk : p.get cid < (x4Toks cid).length),
      X4OrdInv p ev ∧ (∀ c, p.get c ≤ q.get c) ∧ p.get cid = q.get cid ∧
      match (x4Toks cid)[p.get cid]'hk with
      | .push f _ | .pushAny f _ =>
        totPush x4InitFifoLens x4Toks p f - totPop x4Toks p f < bioFifoDepth
      | .pop f _ => totPop x4Toks p f < totPush x4InitFifoLens x4Toks p f
      | .evWait mask => (mask &&& ev.zeroExtend 32) ≠ 0#32
      | _ => True := by
  induction w generalizing p0 ev0 with
  | nil => exact absurd hle hnot
  | cons cid rest ih =>
    rcases hunb with ⟨hk, hg, hrest⟩
    have hinv0' : x4TokOrder.ordInv p0 ev0 := by rwa [x4TokOrder_ordInv]
    have hg0 := hg ev0 hinv0'
    by_cases heq : p0.get cid = q.get cid
    · exact ⟨p0, ev0, cid, hk, hinv0, hle, heq, hg0⟩
    · have hle1 : ∀ c, (p0.set cid (p0.get cid + 1)).get c ≤ q.get c := fun c => by
        by_cases hc : c = cid
        · subst hc; rw [Vec4.get_set_same]; have := hle c; omega
        · rw [Vec4.get_set_of_ne _ (Ne.symm hc)]; exact hle c
      have hcap1 : ∀ f, totPop x4Toks (p0.set cid (p0.get cid + 1)) f ≤
          totPush x4InitFifoLens x4Toks (p0.set cid (p0.get cid + 1)) f ∧
          totPush x4InitFifoLens x4Toks (p0.set cid (p0.get cid + 1)) f -
            totPop x4Toks (p0.set cid (p0.get cid + 1)) f ≤ bioFifoDepth := fun f => by
        rw [totPush_set_succ x4InitFifoLens x4Toks p0 cid hk f,
          totPop_set_succ x4Toks p0 cid hk f]
        have hf := hcap0 f
        cases htk : (x4Toks cid)[p0.get cid]'hk with
        | push fid _ | pushAny fid _ =>
          rw [htk] at hg0
          by_cases hfeq : fid = f
          · subst hfeq; simp only [↓reduceIte, Nat.add_zero]; omega
          · simp only [hfeq, ↓reduceIte, Nat.add_zero]; exact hf
        | pop fid _ =>
          rw [htk] at hg0
          by_cases hfeq : fid = f
          · subst hfeq; simp only [↓reduceIte, Nat.add_zero]; omega
          · simp only [hfeq, ↓reduceIte, Nat.add_zero]; exact hf
        | _ => simp only [Nat.add_zero]; exact hf
      have hstep := x4TokOrder.ord_step p0 ev0 cid hk hinv0' hcap0
      dsimp only at hstep
      rw [x4TokOrder_ordInv] at hstep
      cases htk : (x4Toks cid)[p0.get cid]'hk with
      | push fid idx =>
        rw [htk] at hstep hg0
        exact ih (p0.set cid (p0.get cid + 1)) ev0 (hstep hg0).2 hcap1 hrest hle1 hnot
      | pushAny fid idx =>
        rw [htk] at hstep hg0
        exact ih (p0.set cid (p0.get cid + 1)) ev0 (hstep hg0).2 hcap1 hrest hle1 hnot
      | pop fid idx =>
        rw [htk] at hstep hg0
        exact ih (p0.set cid (p0.get cid + 1)) ev0 (hstep hg0).2 hcap1 hrest hle1 hnot
      | evSet mask =>
        rw [htk] at hstep
        exact ih (p0.set cid (p0.get cid + 1)) (ev0 ||| mask) hstep hcap1 hrest hle1 hnot
      | evClr mask =>
        rw [htk] at hstep
        exact ih (p0.set cid (p0.get cid + 1)) (ev0 &&& ~~~mask) hstep hcap1 hrest hle1 hnot
      | evWait mask =>
        rw [htk] at hstep hg0
        exact ih (p0.set cid (p0.get cid + 1)) ev0 (hstep hg0) hcap1 hrest hle1 hnot
      | halt =>
        rw [htk] at hstep
        exact ih (p0.set cid (p0.get cid + 1)) ev0 hstep.2.2 hcap1 hrest hle1 hnot

private def isEvWaitTok : IoTok → Bool
  | .evWait _ => true
  | _ => false

private theorem isEvWaitTok_shift (b : Vec4 Nat) (t : IoTok) :
    isEvWaitTok (shiftTok b t) = isEvWaitTok t := by
  cases t <;> rfl

private def checkEvWaitPos (ok : List Nat) : Nat → List IoTok → Bool
  | _, [] => true
  | i, t :: rest => (!isEvWaitTok t || ok.contains i) && checkEvWaitPos ok (i + 1) rest

private theorem checkEvWaitPos_sound (ok : List Nat) (off : Nat) (ts : List IoTok)
    (h : checkEvWaitPos ok off ts = true) (i : Nat) (hi : i < ts.length)
    (hw : isEvWaitTok (ts[i]'hi) = true) : off + i ∈ ok := by
  induction ts generalizing off i with
  | nil => cases hi
  | cons t rest ih =>
    simp only [checkEvWaitPos, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hw
      rw [hw] at h
      simpa only [Nat.add_zero, Bool.not_true, Bool.false_or, List.contains_iff_mem] using h.1
    | succ j =>
      simp only [List.getElem_cons_succ] at hw
      have h1 := ih (off + 1) h.2 j (Nat.lt_of_succ_lt_succ hi) hw
      rwa [show off + 1 + j = off + (j + 1) by omega] at h1

private theorem x4Tok_evWait_lad {cid : CoreId} {k : Nat} (hk : k < (x4Toks cid).length)
    {mask : BitVec 32} (htok : (x4Toks cid)[k]'hk = .evWait mask)
    (h1 : ¬k < x4L cid) (h2 : k < x4FinStart cid) :
    ∃ r, r < 255 ∧ (
      (cid = 1 ∧ k = x4LadStart 1 r + 17 ∧ mask = c1CswapWaitMask (254 - r)) ∨
      (cid = 3 ∧ k = x4LadStart 3 r + 17 ∧ mask = c3CswapWaitMask (254 - r)) ∨
      (cid = 0 ∧ k = x4LadStart 0 r + 34 ∧ mask = c0X3WaitMask (254 - r)) ∨
      (cid = 1 ∧ k = x4LadStart 1 r + 34 ∧ mask = c1X3WaitMask (254 - r)) ∨
      (cid = 2 ∧ k = x4LadStart 2 r + 41 ∧ mask = c2AaWaitMask (254 - r)) ∨
      (cid = 0 ∧ k = x4LadStart 0 r + 73 ∧ mask = c0BarWaitMask (254 - r)) ∨
      (cid = 1 ∧ k = x4LadStart 1 r + 60 ∧ mask = c1BarWaitMask (254 - r)) ∨
      (cid = 2 ∧ k = x4LadStart 2 r + 72 ∧ mask = c2BarWaitMask (254 - r))) := by
  have hchkList : ∀ (ts : List IoTok) (ok : List Nat),
      checkEvWaitPos ok 0 ts = true →
      ∀ (i : Nat) (hi : i < ts.length), isEvWaitTok (ts[i]'hi) = true → i ∈ ok :=
    fun ts ok h i hi hw => by simpa only [Nat.zero_add] using checkEvWaitPos_sound ok 0 ts h i hi hw
  have hMaskAt : ∀ {k' : Nat} (heq : k = k') {m : BitVec 32},
      (x4Toks cid)[k']'(heq ▸ hk) = .evWait m → mask = m := by
    intro k' heq m hm; subst heq; exact IoTok.evWait.inj (htok.symm.trans hm)
  have hRpos : 0 < x4R cid := by rcases fin4_cases cid with rfl | rfl | rfl | rfl <;> decide
  let r := (k - x4L cid) / x4R cid
  let loc := (k - x4L cid) % x4R cid
  have hr : r < 255 := by
    dsimp only [r]; unfold x4FinStart x4LadStart at h2; exact Nat.div_lt_of_lt_mul (by omega)
  have hloc : loc < x4R cid := Nat.mod_lt _ hRpos
  have hkeq : k = x4LadStart cid r + loc := by
    dsimp only [r, loc]; unfold x4LadStart
    have := Nat.div_add_mod (k - x4L cid) (x4R cid); omega
  have hwL : isEvWaitTok ((ladTpl (254 - r) cid)[loc]'(by rw [ladTpl_len]; exact hloc)) = true := by
    have h1' : (x4Toks cid)[x4LadStart cid r + loc]'(hkeq ▸ hk) = .evWait mask := by
      simpa only [← hkeq] using htok
    rw [x4Toks_getElem_lad cid hr hloc] at h1'
    have := congrArg isEvWaitTok h1'
    rw [isEvWaitTok_shift] at this
    exact this
  have hmapEq : (ladTpl (254 - r) cid).map isEvWaitTok = (ladTpl 0 cid).map isEvWaitTok := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl <;>
      simp [ladTpl, ladRoundToks, altPushPop, pushRange, popRange, isEvWaitTok]
  have hw0 : isEvWaitTok ((ladTpl 0 cid)[loc]'(by rw [ladTpl_len]; exact hloc)) = true := by
    have hget : ((ladTpl (254 - r) cid).map isEvWaitTok)[loc]'(by
        simp [ladTpl_len]; exact hloc) =
        ((ladTpl 0 cid).map isEvWaitTok)[loc]'(by simp [ladTpl_len]; exact hloc) := by
      simp only [hmapEq]
    simp only [List.getElem_map] at hget
    exact hget.symm.trans hwL
  refine ⟨r, hr, ?_⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hm := hchkList (ladTpl 0 0) [34, 73] (by decide) loc (by rw [ladTpl_len]; exact hloc) hw0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hle | hle
    · have hk' : k = x4LadStart 0 r + 34 := hle ▸ hkeq
      exact .inr (.inr (.inl ⟨rfl, hk',
        hMaskAt hk' (by rw [x4Toks_getElem_lad 0 hr (by decide)]; rfl)⟩))
    · have hk' : k = x4LadStart 0 r + 73 := hle ▸ hkeq
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hk',
        hMaskAt hk' (by rw [x4Toks_getElem_lad 0 hr (by decide)]; rfl)⟩)))))
  · have hm := hchkList (ladTpl 0 1) [17, 34, 60] (by decide) loc
      (by rw [ladTpl_len]; exact hloc) hw0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hle | hle | hle
    · have hk' : k = x4LadStart 1 r + 17 := hle ▸ hkeq
      exact .inl ⟨rfl, hk', hMaskAt hk' (by rw [x4Toks_getElem_lad 1 hr (by decide)]; rfl)⟩
    · have hk' : k = x4LadStart 1 r + 34 := hle ▸ hkeq
      exact .inr (.inr (.inr (.inl ⟨rfl, hk',
        hMaskAt hk' (by rw [x4Toks_getElem_lad 1 hr (by decide)]; rfl)⟩)))
    · have hk' : k = x4LadStart 1 r + 60 := hle ▸ hkeq
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hk',
        hMaskAt hk' (by rw [x4Toks_getElem_lad 1 hr (by decide)]; rfl)⟩))))))
  · have hm := hchkList (ladTpl 0 2) [41, 72] (by decide) loc (by rw [ladTpl_len]; exact hloc) hw0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hle | hle
    · have hk' : k = x4LadStart 2 r + 41 := hle ▸ hkeq
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hk',
        hMaskAt hk' (by rw [x4Toks_getElem_lad 2 hr (by decide)]; rfl)⟩))))
    · have hk' : k = x4LadStart 2 r + 72 := hle ▸ hkeq
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hk',
        hMaskAt hk' (by rw [x4Toks_getElem_lad 2 hr (by decide)]; rfl)⟩))))))
  · have hm := hchkList (ladTpl 0 3) [17] (by decide) loc (by rw [ladTpl_len]; exact hloc) hw0
    simp only [List.mem_singleton] at hm
    have hk' : k = x4LadStart 3 r + 17 := hm ▸ hkeq
    exact .inr (.inl ⟨rfl, hk', hMaskAt hk' (by rw [x4Toks_getElem_lad 3 hr (by decide)]; rfl)⟩)

set_option maxRecDepth 4096 in
private theorem x4Tok_evWait_sg {cid : CoreId} {k : Nat} (hk : k < (x4Toks cid).length)
    {mask : BitVec 32} (htok : (x4Toks cid)[k]'hk = .evWait mask)
    (h3 : ¬k < x4SgStart cid) (h4 : k < x4LastStart cid) :
    ∃ r, r < 19 ∧ (
      (cid = 2 ∧ k = x4SgPos 2 r ∧ mask = 256#32) ∨
      (cid = 0 ∧ k = x4SgPos 0 r + 9 ∧ mask = 512#32) ∨
      (cid = 1 ∧ k = x4SgPos 1 r + 5 ∧ mask = 128#32)) := by
  have hchkList : ∀ (ts : List IoTok) (ok : List Nat),
      checkEvWaitPos ok 0 ts = true →
      ∀ (i : Nat) (hi : i < ts.length), isEvWaitTok (ts[i]'hi) = true → i ∈ ok :=
    fun ts ok h i hi hw => by simpa only [Nat.zero_add] using checkEvWaitPos_sound ok 0 ts h i hi hw
  have hMaskAt : ∀ {k' : Nat} (heq : k = k') {m : BitVec 32},
      (x4Toks cid)[k']'(heq ▸ hk) = .evWait m → mask = m := by
    intro k' heq m hm; subst heq; exact IoTok.evWait.inj (htok.symm.trans hm)
  have hne3 : cid ≠ 3 := by intro hc3; subst hc3; exact h3 h4
  have hSpos : 0 < x4SgR cid := by
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · decide
    · decide
    · decide
    · exact absurd rfl hne3
  let r := (k - x4SgStart cid) / x4SgR cid
  let loc := (k - x4SgStart cid) % x4SgR cid
  have hr : r < 19 := by
    dsimp only [r]; rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · simp [x4LastStart, x4SgR] at h4 ⊢; omega
    · simp [x4LastStart, x4SgR] at h4 ⊢; omega
    · simp [x4LastStart, x4SgR] at h4 ⊢; omega
    · exact absurd rfl hne3
  have hloc : loc < (sgRoundToks r cid).length := by
    dsimp only [r, loc]; rw [sgRoundToks_len]
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · simp only [x4LastStart, x4SgR, fid0_val] at h4 ⊢; split <;> omega
    · simp only [x4LastStart, x4SgR, fid1_val] at h4 ⊢; split <;> omega
    · simp only [x4LastStart, x4SgR, fid2_val] at h4 ⊢; split <;> omega
    · exact absurd rfl hne3
  have hkeq : k = x4SgPos cid r + loc := by
    dsimp only [r, loc]; unfold x4SgPos
    have := Nat.div_add_mod (k - x4SgStart cid) (x4SgR cid); omega
  have hwS : isEvWaitTok ((sgTpl (decide (r < 18)) cid)[loc]'(by
      have := sgRoundToks_eq_shift r cid; rw [this, List.length_map] at hloc
      exact hloc)) = true := by
    have h1' : (x4Toks cid)[x4SgPos cid r + loc]'(hkeq ▸ hk) = .evWait mask := by
      simpa only [← hkeq] using htok
    rw [x4Toks_getElem_sg cid hr hloc] at h1'
    have := congrArg isEvWaitTok h1'
    rw [isEvWaitTok_shift] at this
    exact this
  refine ⟨r, hr, ?_⟩
  rcases fin4_cases cid with rfl | rfl | rfl | rfl
  · have hm : loc ∈ [9] := by
      have hltT : loc < (sgTpl (decide (r < 18)) 0).length := by
        have := sgRoundToks_eq_shift r 0; rw [this, List.length_map] at hloc; exact hloc
      by_cases h18 : r < 18
      · simp only [h18, decide_true] at hwS hltT
        exact hchkList (sgTpl true 0) [9] (by decide) loc hltT hwS
      · simp only [h18, decide_false] at hwS hltT
        exact hchkList (sgTpl false 0) [9] (by decide) loc hltT hwS
    simp only [List.mem_singleton] at hm
    have hkeq' : k = x4SgPos 0 r + 9 := by omega
    refine .inr (.inl ⟨rfl, hkeq', hMaskAt hkeq' ?_⟩)
    have hlt9 : 9 < (sgRoundToks r 0).length := by
      rw [sgRoundToks_len]; split <;> simp [x4SgR]
    rw [x4Toks_getElem_sg 0 hr hlt9 _]
    by_cases h18 : r < 18 <;> simp [sgTpl, shiftTok]
  · have hm : loc ∈ [5] := by
      have hltT : loc < (sgTpl (decide (r < 18)) 1).length := by
        have := sgRoundToks_eq_shift r 1; rw [this, List.length_map] at hloc; exact hloc
      by_cases h18 : r < 18
      · simp only [h18, decide_true] at hwS hltT
        exact hchkList (sgTpl true 1) [5] (by decide) loc hltT hwS
      · simp only [h18, decide_false] at hwS hltT
        exact hchkList (sgTpl false 1) [5] (by decide) loc hltT hwS
    simp only [List.mem_singleton] at hm
    have hkeq' : k = x4SgPos 1 r + 5 := by omega
    refine .inr (.inr ⟨rfl, hkeq', hMaskAt hkeq' ?_⟩)
    have hlt5 : 5 < (sgRoundToks r 1).length := by
      rw [sgRoundToks_len]; split <;> simp [x4SgR]
    rw [x4Toks_getElem_sg 1 hr hlt5 _]
    by_cases h18 : r < 18 <;> simp [h18, sgTpl, shiftTok]
  · have hm : loc ∈ [0] := by
      have hltT : loc < (sgTpl (decide (r < 18)) 2).length := by
        have := sgRoundToks_eq_shift r 2; rw [this, List.length_map] at hloc; exact hloc
      by_cases h18 : r < 18
      · simp only [h18, decide_true] at hwS hltT
        exact hchkList (sgTpl true 2) [0] (by decide) loc hltT hwS
      · simp only [h18, decide_false] at hwS hltT
        exact hchkList (sgTpl false 2) [0] (by decide) loc hltT hwS
    simp only [List.mem_singleton] at hm
    have hkeq' : k = x4SgPos 2 r := by omega
    refine .inl ⟨rfl, hkeq', hMaskAt hkeq' ?_⟩
    have hlt0 : 0 < (sgRoundToks r 2).length := by
      rw [sgRoundToks_len]; split <;> simp [x4SgR]
    have h1' : (x4Toks 2)[x4SgPos 2 r]'(hkeq' ▸ hk) =
        (x4Toks 2)[x4SgPos 2 r + 0]'(by simpa only [Nat.add_zero] using hkeq' ▸ hk) := rfl
    rw [h1', x4Toks_getElem_sg 2 hr hlt0 _]
    by_cases h18 : r < 18 <;> simp [sgTpl, shiftTok]
  · exact absurd rfl hne3

private theorem x4Tok_evWait_classify {cid : CoreId} {k : Nat} (hk : k < (x4Toks cid).length)
    {mask : BitVec 32} (htok : (x4Toks cid)[k]'hk = .evWait mask) :
    (cid = 1 ∧ k = 0 ∧ mask = 1#32) ∨
    (∃ r, r < 255 ∧ (
      (cid = 1 ∧ k = x4LadStart 1 r + 17 ∧ mask = c1CswapWaitMask (254 - r)) ∨
      (cid = 3 ∧ k = x4LadStart 3 r + 17 ∧ mask = c3CswapWaitMask (254 - r)) ∨
      (cid = 0 ∧ k = x4LadStart 0 r + 34 ∧ mask = c0X3WaitMask (254 - r)) ∨
      (cid = 1 ∧ k = x4LadStart 1 r + 34 ∧ mask = c1X3WaitMask (254 - r)) ∨
      (cid = 2 ∧ k = x4LadStart 2 r + 41 ∧ mask = c2AaWaitMask (254 - r)) ∨
      (cid = 0 ∧ k = x4LadStart 0 r + 73 ∧ mask = c0BarWaitMask (254 - r)) ∨
      (cid = 1 ∧ k = x4LadStart 1 r + 60 ∧ mask = c1BarWaitMask (254 - r)) ∨
      (cid = 2 ∧ k = x4LadStart 2 r + 72 ∧ mask = c2BarWaitMask (254 - r)))) ∨
    (cid = 1 ∧ k = x4FinStart 1 + 16 ∧ mask = 1024#32) ∨
    (∃ r, r < 19 ∧ (
      (cid = 2 ∧ k = x4SgPos 2 r ∧ mask = 256#32) ∨
      (cid = 0 ∧ k = x4SgPos 0 r + 9 ∧ mask = 512#32) ∨
      (cid = 1 ∧ k = x4SgPos 1 r + 5 ∧ mask = 128#32))) := by
  have hkTot : k < x4TotLen cid := by rwa [x4Toks_length] at hk
  have hchkList : ∀ (ts : List IoTok) (ok : List Nat),
      checkEvWaitPos ok 0 ts = true →
      ∀ (i : Nat) (hi : i < ts.length), isEvWaitTok (ts[i]'hi) = true → i ∈ ok :=
    fun ts ok h i hi hw => by simpa only [Nat.zero_add] using checkEvWaitPos_sound ok 0 ts h i hi hw
  have hMaskAt : ∀ {k' : Nat} (heq : k = k') {m : BitVec 32},
      (x4Toks cid)[k']'(heq ▸ hk) = .evWait m → mask = m := by
    intro k' heq m hm; subst heq; exact IoTok.evWait.inj (htok.symm.trans hm)
  have hwTrue : isEvWaitTok ((x4Toks cid)[k]'hk) = true := by rw [htok]; rfl
  by_cases h1 : k < x4L cid
  · rw [x4Toks_getElem_init cid h1 hk] at hwTrue
    rcases fin4_cases cid with rfl | rfl | rfl | rfl
    · cases hchkList (initToks 0) [] (by decide) k (by rw [initToks_len]; exact h1) hwTrue
    · have hm := hchkList (initToks 1) [0] (by decide) k (by rw [initToks_len]; exact h1) hwTrue
      simp only [List.mem_singleton] at hm
      exact .inl ⟨rfl, hm, hMaskAt hm (by rw [x4Toks_getElem_init 1 (by decide)]; rfl)⟩
    · cases hchkList (initToks 2) [] (by decide) k (by rw [initToks_len]; exact h1) hwTrue
    · cases hchkList (initToks 3) [] (by decide) k (by rw [initToks_len]; exact h1) hwTrue
  · by_cases h2 : k < x4FinStart cid
    · exact .inr (.inl (x4Tok_evWait_lad hk htok h1 h2))
    · by_cases h3 : k < x4SgStart cid
      · have hloc : k - x4FinStart cid < x4FinLen cid := by unfold x4SgStart at h3; omega
        have hkeq : k = x4FinStart cid + (k - x4FinStart cid) := by omega
        have hwF : isEvWaitTok ((finTpl cid)[k - x4FinStart cid]'(by
            have := finInitToks_len cid; rw [finInitToks_eq_shift, List.length_map] at this
            omega)) = true := by
          have h1' : (x4Toks cid)[x4FinStart cid + (k - x4FinStart cid)]'(hkeq ▸ hk) =
              .evWait mask := by simpa only [← hkeq] using htok
          rw [x4Toks_getElem_fin cid hloc] at h1'
          have := congrArg isEvWaitTok h1'
          rw [isEvWaitTok_shift] at this
          exact this
        rcases fin4_cases cid with rfl | rfl | rfl | rfl
        · cases hchkList (finTpl 0) [] (by decide) (k - x4FinStart 0) _ hwF
        · have hm := hchkList (finTpl 1) [16] (by decide) (k - x4FinStart 1) _ hwF
          simp only [List.mem_singleton] at hm
          have hkeq' : k = x4FinStart 1 + 16 := by omega
          exact .inr (.inr (.inl ⟨rfl, hkeq',
            hMaskAt hkeq' (by rw [x4Toks_getElem_fin 1 (by decide)]; rfl)⟩))
        · cases hchkList (finTpl 2) [] (by decide) (k - x4FinStart 2) _ hwF
        · cases hchkList (finTpl 3) [] (by decide) (k - x4FinStart 3) _ hwF
      · by_cases h4 : k < x4LastStart cid
        · exact .inr (.inr (.inr (x4Tok_evWait_sg hk htok h3 h4)))
        · have hloc : k - x4LastStart cid < x4LastLen cid := by unfold x4TotLen at hkTot; omega
          have hkeq : k = x4LastStart cid + (k - x4LastStart cid) := by omega
          have hwL : isEvWaitTok ((lastTpl cid)[k - x4LastStart cid]'(by
              have := sgLastToks_len cid; rw [sgLastToks_eq_shift, List.length_map] at this
              omega)) = true := by
            have h1' : (x4Toks cid)[x4LastStart cid + (k - x4LastStart cid)]'(hkeq ▸ hk) =
                .evWait mask := by simpa only [← hkeq] using htok
            rw [x4Toks_getElem_last cid hloc] at h1'
            have := congrArg isEvWaitTok h1'
            rw [isEvWaitTok_shift] at this
            exact this
          rcases fin4_cases cid with rfl | rfl | rfl | rfl
          · cases hchkList (lastTpl 0) [] (by decide) _ _ hwL
          · cases hchkList (lastTpl 1) [] (by decide) _ _ hwL
          · cases hchkList (lastTpl 2) [] (by decide) _ _ hwL
          · simp [x4LastLen] at hloc

private theorem lad_e3_div_pw {e3 r : Nat} (h1 : x4LadStart 3 r ≤ e3)
    (h2 : e3 < x4LadStart 3 (r + 1)) :
    (e3 - 8) / 89 = r ∧ (e3 - 8) % 89 = e3 - x4LadStart 3 r := by
  simp only [x4LadStart, x4L, x4R, fid3_val, Nat.mul_succ] at h1 h2 ⊢
  have hd : (e3 - 8) / 89 = r := by
    have hlo : r ≤ (e3 - 8) / 89 := by
      have := Nat.div_le_div_right (c := 89) (show 89 * r ≤ e3 - 8 by omega)
      rwa [Nat.mul_div_cancel_left r (by decide)] at this
    have hhi : (e3 - 8) / 89 < r + 1 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hm := Nat.div_add_mod (e3 - 8) 89
  rw [hd] at hm
  exact ⟨hd, by omega⟩

private theorem fin3_ge_lad_pw {r : Nat} (hr : r < 255) : x4LadStart 3 (r + 1) ≤ x4FinStart 3 := by
  simp only [x4FinStart, x4LadStart, x4L, x4R, fid3_val]
  have := Nat.mul_le_mul_left 89 (show r + 1 ≤ 255 by omega); omega

private theorem x4EvWait_persist_lad {p q : Vec4 Nat} {evp evq : BitVec 24} {cid : CoreId}
    (hinvP : X4OrdInv p evp) (hinvQ : X4OrdInv q evq)
    (hle : ∀ c, p.get c ≤ q.get c) (heq : p.get cid = q.get cid)
    (hkP : p.get cid < (x4Toks cid).length) {mask : BitVec 32}
    (htokP : (x4Toks cid)[p.get cid]'hkP = .evWait mask)
    (hwaitP : (mask &&& evp.zeroExtend 32) ≠ 0#32) {r : Nat} (hr : r < 255)
    (hL : (cid = 1 ∧ p.get cid = x4LadStart 1 r + 17 ∧ mask = c1CswapWaitMask (254 - r)) ∨
      (cid = 3 ∧ p.get cid = x4LadStart 3 r + 17 ∧ mask = c3CswapWaitMask (254 - r)) ∨
      (cid = 0 ∧ p.get cid = x4LadStart 0 r + 34 ∧ mask = c0X3WaitMask (254 - r)) ∨
      (cid = 1 ∧ p.get cid = x4LadStart 1 r + 34 ∧ mask = c1X3WaitMask (254 - r)) ∨
      (cid = 2 ∧ p.get cid = x4LadStart 2 r + 41 ∧ mask = c2AaWaitMask (254 - r)) ∨
      (cid = 0 ∧ p.get cid = x4LadStart 0 r + 73 ∧ mask = c0BarWaitMask (254 - r)) ∨
      (cid = 1 ∧ p.get cid = x4LadStart 1 r + 60 ∧ mask = c1BarWaitMask (254 - r)) ∨
      (cid = 2 ∧ p.get cid = x4LadStart 2 r + 72 ∧ mask = c2BarWaitMask (254 - r))) :
    (mask &&& evq.zeroExtend 32) ≠ 0#32 := by
  have hle0 : p.e0 ≤ q.e0 := hle 0
  have hle1 : p.e1 ≤ q.e1 := hle 1
  have hle3 : p.e3 ≤ q.e3 := hle 3
  have hpar : (254 - r) % 2 = r % 2 := by omega
  have hCQ := hinvQ.2.1.2.2.2.2.1 r hr
  have hge8 : ∀ {e3 : Nat}, x4LadStart 3 r ≤ e3 → ¬(e3 < 8) := fun {e3} h => by
    simp [x4LadStart, x4L, x4R, fid3_val] at h; omega
  have hfin := fin3_ge_lad_pw hr
  rcases hL with ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩ |
    ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩
  -- 2a. C1 loc 17 (bit 7/8)
  · have h0ge : x4LadStart 0 r + 18 ≤ q.e0 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr, .inl ⟨rfl, by omega, rfl, rfl⟩⟩))) hle0
    have hq1 : q.e1 = x4LadStart 1 r + 17 := by change q.get 1 = _; omega
    have he3lo : x4LadStart 3 r + 16 ≤ q.e3 := hCQ.2.1 (by omega)
    have he3hi : q.e3 < x4LadStart 3 r + 83 := Classical.byContradiction fun h => by
      have h2 := hCQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
      have h1 := hCQ.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
      omega
    have hltN : q.e3 < x4LadStart 3 (r + 1) := by
      simp [x4LadStart, x4R, fid3_val] at he3hi ⊢; omega
    have ⟨hd, _⟩ := lad_e3_div_pw (by omega) hltN
    have hge8q : ¬(q.e3 < 8) := hge8 (by omega)
    have hltFq : q.e3 < x4FinStart 3 := by omega
    by_cases hev : r % 2 = 0
    · exact evWait_of_x4EvBit (b := 7) (by decide)
        (by simp [c1CswapWaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hev, h0ge])
    · have hodd : r % 2 = 1 := by omega
      exact evWait_of_x4EvBit (b := 8) (by decide)
        (by simp [c1CswapWaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hodd, h0ge])
  -- 2b. C3 loc 17 (bit 7/8)
  · have h0ge : x4LadStart 0 r + 18 ≤ q.e0 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr, .inr (.inl ⟨rfl, by omega, rfl, rfl⟩)⟩))) hle0
    have hq3 : q.e3 = x4LadStart 3 r + 17 := by change q.get 3 = _; omega
    have hltN : q.e3 < x4LadStart 3 (r + 1) := by
      simp [x4LadStart, x4R, fid3_val] at hq3 ⊢; omega
    have ⟨hd, _⟩ := lad_e3_div_pw (by omega) hltN
    have hge8q : ¬(q.e3 < 8) := hge8 (by omega)
    have hltFq : q.e3 < x4FinStart 3 := by omega
    by_cases hev : r % 2 = 0
    · exact evWait_of_x4EvBit (b := 7) (by decide)
        (by simp [c3CswapWaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hev, h0ge])
    · have hodd : r % 2 = 1 := by omega
      exact evWait_of_x4EvBit (b := 8) (by decide)
        (by simp [c3CswapWaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hodd, h0ge])
  -- 2c. C0 loc 34 (bit 3/4)
  · have h3ge : x4LadStart 3 r + 35 ≤ q.e3 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr, .inr (.inr (.inl ⟨rfl, by omega, rfl, rfl⟩))⟩))) hle3
    have hq0 : q.e0 = x4LadStart 0 r + 34 := by change q.get 0 = _; omega
    have he3hi : q.e3 < x4LadStart 3 r + 87 := Classical.byContradiction fun h => by
      have := hCQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega); omega
    have hltN : q.e3 < x4LadStart 3 (r + 1) := by
      simp [x4LadStart, x4R, fid3_val] at he3hi ⊢; omega
    have ⟨hd, hm⟩ := lad_e3_div_pw (by omega) hltN
    have hge8q : ¬(q.e3 < 8) := hge8 (by omega)
    have hltFq : ¬(x4FinStart 3 ≤ q.e3) := by omega
    by_cases hev : r % 2 = 0
    · exact evWait_of_x4EvBit (b := 3) (by decide)
        (by simp [c0X3WaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hm, hev]; omega)
    · have hodd : r % 2 = 1 := by omega
      exact evWait_of_x4EvBit (b := 4) (by decide)
        (by simp [c0X3WaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hm, hodd]; omega)
  -- 2d. C1 loc 34 (bit 3/4)
  · have h3ge : x4LadStart 3 r + 35 ≤ q.e3 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr, .inr (.inr (.inr (.inl ⟨rfl, by omega, rfl, rfl⟩)))⟩))) hle3
    have hq1 : q.e1 = x4LadStart 1 r + 34 := by change q.get 1 = _; omega
    have he3hi : q.e3 < x4LadStart 3 r + 83 := Classical.byContradiction fun h => by
      have h2 := hCQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
      have h1 := hCQ.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)
      omega
    have hltN : q.e3 < x4LadStart 3 (r + 1) := by
      simp [x4LadStart, x4R, fid3_val] at he3hi ⊢; omega
    have ⟨hd, hm⟩ := lad_e3_div_pw (by omega) hltN
    have hge8q : ¬(q.e3 < 8) := hge8 (by omega)
    have hltFq : ¬(x4FinStart 3 ≤ q.e3) := by omega
    by_cases hev : r % 2 = 0
    · exact evWait_of_x4EvBit (b := 3) (by decide)
        (by simp [c1X3WaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hm, hev]; omega)
    · have hodd : r % 2 = 1 := by omega
      exact evWait_of_x4EvBit (b := 4) (by decide)
        (by simp [c1X3WaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hm, hodd]; omega)
  -- 2e. C2 loc 41 (bit 5/6)
  · have h1ge : x4LadStart 1 r + 60 ≤ q.e1 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr, .inr (.inr (.inr (.inr (.inl ⟨rfl, by omega, rfl, rfl⟩))))⟩))) hle1
    have hq2 : q.e2 = x4LadStart 2 r + 41 := by change q.get 2 = _; omega
    have he3lo : x4LadStart 3 r + 19 ≤ q.e3 := hCQ.2.2.2.2.2.2.1 (by omega)
    have he3hi : q.e3 < x4LadStart 3 r + 83 := Classical.byContradiction fun h => by
      have := hCQ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega); omega
    have hltN : q.e3 < x4LadStart 3 (r + 1) := by
      simp [x4LadStart, x4R, fid3_val] at he3hi ⊢; omega
    have ⟨hd, _⟩ := lad_e3_div_pw (by omega) hltN
    have hge8q : ¬(q.e3 < 8) := hge8 (by omega)
    have hltFq : ¬(x4FinStart 3 ≤ q.e3) := by omega
    by_cases hev : r % 2 = 0
    · exact evWait_of_x4EvBit (b := 5) (by decide)
        (by simp [c2AaWaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hev, h1ge])
    · have hodd : r % 2 = 1 := by omega
      exact evWait_of_x4EvBit (b := 6) (by decide)
        (by simp [c2AaWaitMask, hpar, hev]) hinvQ
        (by simp [x4EvBit, hge8q, hltFq, hd, hodd, h1ge])
  -- 2f. C0 loc 73 (bit 1/2)
  · have hkp1 : p.get 0 + 1 = x4LadStart 0 (r + 1) := by
      simp [x4LadStart, x4R, Nat.mul_succ] at hkp ⊢; omega
    have h3ge : x4LadStart 3 (r + 1) ≤ q.e3 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr, .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hkp1, rfl, rfl⟩)))))⟩)))
      hle3
    have hq0 : q.e0 = x4LadStart 0 r + 73 := by change q.get 0 = _; omega
    by_cases hlast : r = 254
    · subst hlast
      exact evWait_of_x4EvBit (b := 1) (by decide) (by decide) hinvQ
        (by simp [x4EvBit, show ¬(q.e3 < 8) by
              simp [x4LadStart, x4L, x4R, fid3_val] at h3ge; omega,
            show x4FinStart 3 ≤ q.e3 by unfold x4FinStart; exact h3ge])
    · have hr1 : r + 1 < 255 := by omega
      have hCQ1 := hinvQ.2.1.2.2.2.2.1 (r + 1) hr1
      have he3hi : q.e3 < x4LadStart 3 (r + 1) + 18 := Classical.byContradiction fun h => by
        have := hCQ1.2.2.2.2.1 (by omega)
        simp [x4LadStart, x4R, Nat.mul_succ] at hq0 this; omega
      have hltN : q.e3 < x4LadStart 3 (r + 1 + 1) := by
        simp [x4LadStart, x4R, fid3_val, Nat.mul_add] at he3hi ⊢; omega
      have ⟨hd, hm⟩ := lad_e3_div_pw h3ge hltN
      have hge8' : ¬(q.e3 < 8) := by simp [x4LadStart, x4L, x4R, fid3_val] at h3ge; omega
      have hltF : ¬(x4FinStart 3 ≤ q.e3) := by have := fin3_ge_lad_pw hr1; omega
      by_cases hev : r % 2 = 0
      · exact evWait_of_x4EvBit (b := 1) (by decide)
          (by simp [c0BarWaitMask, hpar, hev]) hinvQ
          (by simp only [x4EvBit, hge8', hltF, ↓reduceIte, hd, hm]
              exact decide_eq_true (by omega))
      · exact evWait_of_x4EvBit (b := 2) (by decide)
          (by simp [c0BarWaitMask, hpar, hev]) hinvQ
          (by simp only [x4EvBit, hge8', hltF, ↓reduceIte, hd, hm]
              exact decide_eq_true (by omega))
  -- 2g. C1 loc 60 (bit 1/2)
  · have hkp1 : p.get 1 + 1 = x4LadStart 1 (r + 1) := by
      simp [x4LadStart, x4R, Nat.mul_succ] at hkp ⊢; omega
    have h3ge : x4LadStart 3 (r + 1) ≤ q.e3 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr,
          .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, hkp1, rfl, rfl⟩))))))⟩))) hle3
    have hq1 : q.e1 = x4LadStart 1 r + 60 := by change q.get 1 = _; omega
    by_cases hlast : r = 254
    · subst hlast
      exact evWait_of_x4EvBit (b := 1) (by decide) (by decide) hinvQ
        (by simp [x4EvBit, show ¬(q.e3 < 8) by
              simp [x4LadStart, x4L, x4R, fid3_val] at h3ge; omega,
            show x4FinStart 3 ≤ q.e3 by unfold x4FinStart; exact h3ge])
    · have hr1 : r + 1 < 255 := by omega
      have hCQ1 := hinvQ.2.1.2.2.2.2.1 (r + 1) hr1
      have he3hi : q.e3 < x4LadStart 3 (r + 1) + 17 := Classical.byContradiction fun h => by
        have := hCQ1.2.2.1 (by omega)
        simp [x4LadStart, x4R, Nat.mul_succ] at hq1 this; omega
      have hltN : q.e3 < x4LadStart 3 (r + 1 + 1) := by
        simp [x4LadStart, x4R, fid3_val, Nat.mul_add] at he3hi ⊢; omega
      have ⟨hd, hm⟩ := lad_e3_div_pw h3ge hltN
      have hge8' : ¬(q.e3 < 8) := by simp [x4LadStart, x4L, x4R, fid3_val] at h3ge; omega
      have hltF : ¬(x4FinStart 3 ≤ q.e3) := by have := fin3_ge_lad_pw hr1; omega
      by_cases hev : r % 2 = 0
      · exact evWait_of_x4EvBit (b := 1) (by decide)
          (by simp [c1BarWaitMask, hpar, hev]) hinvQ
          (by simp only [x4EvBit, hge8', hltF, ↓reduceIte, hd, hm]
              exact decide_eq_true (by omega))
      · exact evWait_of_x4EvBit (b := 2) (by decide)
          (by simp [c1BarWaitMask, hpar, hev]) hinvQ
          (by simp only [x4EvBit, hge8', hltF, ↓reduceIte, hd, hm]
              exact decide_eq_true (by omega))
  -- 2h. C2 loc 72 (bit 1/2)
  · have hkp1 : p.get 2 + 1 = x4LadStart 2 (r + 1) := by
      simp [x4LadStart, x4R, Nat.mul_succ] at hkp ⊢; omega
    have h3ge : x4LadStart 3 (r + 1) ≤ q.e3 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inl ⟨r, hr,
          .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, hkp1, rfl, rfl⟩))))))⟩))) hle3
    have hq2 : q.e2 = x4LadStart 2 r + 72 := by change q.get 2 = _; omega
    by_cases hlast : r = 254
    · subst hlast
      exact evWait_of_x4EvBit (b := 1) (by decide) (by decide) hinvQ
        (by simp [x4EvBit, show ¬(q.e3 < 8) by
              simp [x4LadStart, x4L, x4R, fid3_val] at h3ge; omega,
            show x4FinStart 3 ≤ q.e3 by unfold x4FinStart; exact h3ge])
    · have hr1 : r + 1 < 255 := by omega
      have hCQ1 := hinvQ.2.1.2.2.2.2.1 (r + 1) hr1
      have he3hi : q.e3 < x4LadStart 3 (r + 1) + 34 := Classical.byContradiction fun h => by
        have := hCQ1.2.2.2.2.2.2.2.1 (by omega)
        simp [x4LadStart, x4R, Nat.mul_succ] at hq2 this; omega
      have hltN : q.e3 < x4LadStart 3 (r + 1 + 1) := by
        simp [x4LadStart, x4R, fid3_val, Nat.mul_add] at he3hi ⊢; omega
      have ⟨hd, hm⟩ := lad_e3_div_pw h3ge hltN
      have hge8' : ¬(q.e3 < 8) := by simp [x4LadStart, x4L, x4R, fid3_val] at h3ge; omega
      have hltF : ¬(x4FinStart 3 ≤ q.e3) := by have := fin3_ge_lad_pw hr1; omega
      by_cases hev : r % 2 = 0
      · exact evWait_of_x4EvBit (b := 1) (by decide)
          (by simp [c2BarWaitMask, hpar, hev]) hinvQ
          (by simp only [x4EvBit, hge8', hltF, ↓reduceIte, hd, hm]
              exact decide_eq_true (by omega))
      · exact evWait_of_x4EvBit (b := 2) (by decide)
          (by simp [c2BarWaitMask, hpar, hev]) hinvQ
          (by simp only [x4EvBit, hge8', hltF, ↓reduceIte, hd, hm]
              exact decide_eq_true (by omega))

set_option maxRecDepth 4096 in
private theorem x4EvWait_persist_sg {p q : Vec4 Nat} {evp evq : BitVec 24} {cid : CoreId}
    (hinvP : X4OrdInv p evp) (hinvQ : X4OrdInv q evq)
    (hle : ∀ c, p.get c ≤ q.get c) (heq : p.get cid = q.get cid)
    (hkP : p.get cid < (x4Toks cid).length) {mask : BitVec 32}
    (htokP : (x4Toks cid)[p.get cid]'hkP = .evWait mask)
    (hwaitP : (mask &&& evp.zeroExtend 32) ≠ 0#32) {r : Nat} (hr : r < 19)
    (hS : (cid = 2 ∧ p.get cid = x4SgPos 2 r ∧ mask = 256#32) ∨
      (cid = 0 ∧ p.get cid = x4SgPos 0 r + 9 ∧ mask = 512#32) ∨
      (cid = 1 ∧ p.get cid = x4SgPos 1 r + 5 ∧ mask = 128#32)) :
    (mask &&& evq.zeroExtend 32) ≠ 0#32 := by
  have hle0 : p.e0 ≤ q.e0 := hle 0
  have hle1 : p.e1 ≤ q.e1 := hle 1
  have hle2 : p.e2 ≤ q.e2 := hle 2
  have hle3 : p.e3 ≤ q.e3 := hle 3
  rcases hS with ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩ | ⟨rfl, hkp, rfl⟩
  -- 4a. C2 loc 0 (bit 8)
  · have h3ge : x4FinStart 3 ≤ p.e3 := by
      have hL254 := hinvP.2.1.2.2.2.2.1 254 (by omega)
      have hp2 : p.e2 = x4SgPos 2 r := by simpa [Vec4.get] using hkp
      have hge2 : x4LadStart 2 255 ≤ p.e2 := by
        rw [hp2]; unfold x4SgPos x4SgStart x4FinStart; omega
      exact hL254.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hge2
    have hbP : x4EvBit p 8 = true := by
      rw [← hinvP.2.2 8 (by decide)]
      exact evWait_bit_of_val (by decide) rfl hwaitP
    have hq2eq : q.e2 = p.e2 := by change q.get 2 = p.get 2; exact heq.symm
    have hge8P : ¬(p.e3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at h3ge; omega
    have hge8Q : ¬(q.e3 < 8) := by omega
    have hltFP : ¬(p.e3 < x4FinStart 3) := by omega
    have hltFQ : ¬(q.e3 < x4FinStart 3) := by omega
    simp only [x4EvBit, hge8P, hltFP, ↓reduceIte] at hbP
    refine evWait_of_x4EvBit (b := 8) (by decide) rfl hinvQ ?_
    simp only [x4EvBit, hge8Q, hltFQ, ↓reduceIte, hq2eq]
    have hmono1 : (if p.e1 < x4SgStart 1 then 0
        else if x4SgStart 1 + 18 * 12 ≤ p.e1 then 19
        else 1 + (p.e1 - x4SgStart 1) / 12) ≤
        (if q.e1 < x4SgStart 1 then 0
        else if x4SgStart 1 + 18 * 12 ≤ q.e1 then 19
        else 1 + (q.e1 - x4SgStart 1) / 12) := by
      by_cases h1p : p.e1 < x4SgStart 1
      · simp only [h1p, ↓reduceIte]; exact Nat.zero_le _
      · have h1q : ¬(q.e1 < x4SgStart 1) := by omega
        simp only [h1p, h1q, ↓reduceIte]
        by_cases h2p : x4SgStart 1 + 18 * 12 ≤ p.e1
        · have h2q : x4SgStart 1 + 18 * 12 ≤ q.e1 := by omega
          simp only [h2p, h2q, ↓reduceIte]; exact Nat.le_refl 19
        · simp only [h2p, ↓reduceIte]
          by_cases h2q : x4SgStart 1 + 18 * 12 ≤ q.e1
          · simp only [h2q, ↓reduceIte]; omega
          · simp only [h2q, ↓reduceIte]
            have := Nat.div_le_div_right (c := 12)
              (show p.e1 - x4SgStart 1 ≤ q.e1 - x4SgStart 1 by omega)
            omega
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hbP) hmono1)
  -- 4b. C0 loc 9 (bit 9)
  · have hbP : x4EvBit p 9 = true := by
      rw [← hinvP.2.2 9 (by decide)]
      exact evWait_bit_of_val (by decide) rfl hwaitP
    have hq0eq : q.e0 = p.e0 := by change q.get 0 = p.get 0; exact heq.symm
    simp only [x4EvBit] at hbP
    refine evWait_of_x4EvBit (b := 9) (by decide) rfl hinvQ ?_
    simp only [x4EvBit, hq0eq]
    have hmono2 : (if p.e2 < x4SgStart 2 then 0
        else if x4LastStart 2 ≤ p.e2 then 19
        else (p.e2 - x4SgStart 2) / 12 + if 10 ≤ (p.e2 - x4SgStart 2) % 12 then 1 else 0) ≤
        (if q.e2 < x4SgStart 2 then 0
        else if x4LastStart 2 ≤ q.e2 then 19
        else (q.e2 - x4SgStart 2) / 12 + if 10 ≤ (q.e2 - x4SgStart 2) % 12 then 1 else 0) := by
      have hlast2 : x4LastStart 2 = x4SgStart 2 + 19 * 12 := rfl
      by_cases h1p : p.e2 < x4SgStart 2
      · simp only [h1p, ↓reduceIte]; exact Nat.zero_le _
      · have h1q : ¬(q.e2 < x4SgStart 2) := by omega
        simp only [h1p, h1q, ↓reduceIte]
        by_cases h2p : x4LastStart 2 ≤ p.e2
        · have h2q : x4LastStart 2 ≤ q.e2 := by omega
          simp only [h2p, h2q, ↓reduceIte]; exact Nat.le_refl 19
        · simp only [h2p, ↓reduceIte]
          by_cases h2q : x4LastStart 2 ≤ q.e2
          · simp only [h2q, ↓reduceIte]
            have hd : (p.e2 - x4SgStart 2) / 12 < 19 := Nat.div_lt_of_lt_mul (by omega)
            split <;> omega
          · simp only [h2q, ↓reduceIte]
            have hd := Nat.div_le_div_right (c := 12)
              (show p.e2 - x4SgStart 2 ≤ q.e2 - x4SgStart 2 by omega)
            have hm1 := Nat.div_add_mod (p.e2 - x4SgStart 2) 12
            have hm2 := Nat.div_add_mod (q.e2 - x4SgStart 2) 12
            have hlt1 := Nat.mod_lt (p.e2 - x4SgStart 2) (by decide : 0 < 12)
            have hlt2 := Nat.mod_lt (q.e2 - x4SgStart 2) (by decide : 0 < 12)
            split <;> split <;> omega
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hbP) hmono2)
  -- 4c. C1 loc 5 (bit 7)
  · have h0ge : x4SgPos 0 r + 13 ≤ p.e0 :=
      x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inr (.inr (.inr ⟨r, hr, .inr (.inr ⟨rfl, by omega, rfl, rfl⟩)⟩))))
    have h3ge : x4FinStart 3 ≤ p.e3 := by
      have hL254 := hinvP.2.1.2.2.2.2.1 254 (by omega)
      have hp1 : p.e1 = x4SgPos 1 r + 5 := by simpa [Vec4.get] using hkp
      have hge1 : x4LadStart 1 255 ≤ p.e1 := by
        rw [hp1]; unfold x4SgPos x4SgStart x4FinStart; omega
      exact hL254.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hge1
    have hbP : x4EvBit p 7 = true := by
      rw [← hinvP.2.2 7 (by decide)]
      exact evWait_bit_of_val (by decide) rfl hwaitP
    have hq1eq : q.e1 = p.e1 := by change q.get 1 = p.get 1; exact heq.symm
    have hge8P : ¬(p.e3 < 8) := by simp [x4FinStart, x4LadStart, x4L, x4R, fid3_val] at h3ge; omega
    have hge8Q : ¬(q.e3 < 8) := by omega
    have hltFP : ¬(p.e3 < x4FinStart 3) := by omega
    have hltFQ : ¬(q.e3 < x4FinStart 3) := by omega
    have hgeSgP : ¬(p.e0 < x4SgStart 0) := by unfold x4SgPos at h0ge; omega
    have hgeSgQ : ¬(q.e0 < x4SgStart 0) := by omega
    simp only [x4EvBit, hge8P, hltFP, hgeSgP, ↓reduceIte] at hbP
    refine evWait_of_x4EvBit (b := 7) (by decide) rfl hinvQ ?_
    simp only [x4EvBit, hge8Q, hltFQ, hgeSgQ, ↓reduceIte, hq1eq]
    have hmono0 : min 19 ((p.e0 - x4SgStart 0) / 13) ≤ min 19 ((q.e0 - x4SgStart 0) / 13) := by
      have hdiv' := Nat.div_le_div_right (c := 13) (Nat.sub_le_sub_right hle0 (x4SgStart 0))
      exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, Nat.le_trans (Nat.min_le_right _ _) hdiv'⟩
    exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hbP) hmono0)

private theorem x4EvWait_persist {p q : Vec4 Nat} {evp evq : BitVec 24} {cid : CoreId}
    (hinvP : X4OrdInv p evp) (hinvQ : X4OrdInv q evq)
    (hle : ∀ c, p.get c ≤ q.get c) (heq : p.get cid = q.get cid)
    (hkP : p.get cid < (x4Toks cid).length) {mask : BitVec 32}
    (htokP : (x4Toks cid)[p.get cid]'hkP = .evWait mask)
    (hwaitP : (mask &&& evp.zeroExtend 32) ≠ 0#32) :
    (mask &&& evq.zeroExtend 32) ≠ 0#32 := by
  have hle0 : p.e0 ≤ q.e0 := hle 0
  rcases x4Tok_evWait_classify hkP htokP with
    ⟨rfl, hkp, rfl⟩ | ⟨r, hr, hL⟩ | ⟨rfl, hkp, rfl⟩ | ⟨r, hr, hS⟩
  · have h17 : 17 ≤ p.e0 :=
      x4Causal_evWait hinvP hkP htokP hwaitP (.inl ⟨rfl, by omega, rfl, rfl⟩)
    exact evWait_of_x4EvBit (b := 0) (by decide) rfl hinvQ (by simp [x4EvBit]; omega)
  · exact x4EvWait_persist_lad hinvP hinvQ hle heq hkP htokP hwaitP hr hL
  · have h0ge : x4FinStart 0 + 18 ≤ q.e0 := Nat.le_trans
      (x4Causal_evWait hinvP hkP htokP hwaitP
        (.inr (.inr (.inl ⟨rfl, by omega, rfl, rfl⟩)))) hle0
    exact evWait_of_x4EvBit (b := 10) (by decide) rfl hinvQ (by simp [x4EvBit]; omega)
  · exact x4EvWait_persist_sg hinvP hinvQ hle heq hkP htokP hwaitP hr hS

public section

/-- **Decidable-Certified Arbitrary-Interleaving Kahn Progress (`x4_kahn_progress`):**
At EVERY reachable non-terminal state `X4OrdInv q ev` with `q.e0 < x4TotLen 0` (Core 0 not yet
halted), there exists a core `cid ∈ {0, 1, 2, 3}` whose next IO token in `x4Toks cid` is strictly
unblocked (FIFO writable for push, FIFO readable for pop, or event bit asserted for `evWait`). -/
theorem x4_kahn_progress {q : Vec4 Nat} {ev : BitVec 24}
    (hinv : X4OrdInv q ev) (hlt0 : q.e0 < x4TotLen 0) :
    ∃ (cid : CoreId) (hk : q.get cid < (x4Toks cid).length),
      match (x4Toks cid)[q.get cid]'hk with
      | .push f _ | .pushAny f _ =>
        totPush x4InitFifoLens x4Toks q f - totPop x4Toks q f < bioFifoDepth
      | .pop f _ => totPop x4Toks q f < totPush x4InitFifoLens x4Toks q f
      | .evWait mask => (mask &&& ev.zeroExtend 32) ≠ 0#32
      | _ => True := by
  have hcap0 : ∀ f, totPop x4Toks ⟨0, 0, 0, 0⟩ f ≤
      totPush x4InitFifoLens x4Toks ⟨0, 0, 0, 0⟩ f ∧
      totPush x4InitFifoLens x4Toks ⟨0, 0, 0, 0⟩ f -
        totPop x4Toks ⟨0, 0, 0, 0⟩ f ≤ bioFifoDepth := fun f => by
    have hz : ∀ c : CoreId, (⟨0, 0, 0, 0⟩ : Vec4 Nat).get c = 0 := fun c => by
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> rfl
    simp only [totPush, totPop, hz, List.take_zero, countTokPush, countTokPop, x4InitFifoLens,
      bioFifoDepth]
    rcases fin4_cases f with rfl | rfl | rfl | rfl <;> decide
  have hnot : ¬(∀ c, (schedProgress x4IoWave ⟨0, 0, 0, 0⟩).get c ≤ q.get c) := by
    intro hall
    have h0 := hall 0
    rw [x4IoWave_progress] at h0
    change x4TotLen 0 ≤ q.e0 at h0
    omega
  have hInit : X4OrdInv ⟨0, 0, 0, 0⟩ 0#24 := x4TokOrder_ordInv ▸ x4TokOrder.ord_init
  obtain ⟨p, evp, cid, hkP, hinvP, hle, heq, hunbP⟩ :=
    x4_wave_frontier x4IoWave ⟨0, 0, 0, 0⟩ q 0#24 hInit hcap0 x4IoWave_unblocked
      (fun c => by rcases fin4_cases c with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _) hnot
  have hkQ : q.get cid < (x4Toks cid).length := heq ▸ hkP
  refine ⟨cid, hkQ, ?_⟩
  have hIdxP := x4Tok_idx_match hinvP.1 hinvP.2.1 hkP
  have hIdxQ := x4Tok_idx_match hinv.1 hinv.2.1 hkQ
  have hEqTok : (x4Toks cid)[q.get cid]'hkQ = (x4Toks cid)[p.get cid]'hkP := by
    simp only [heq]
  rw [hEqTok] at hIdxQ ⊢
  cases htk : (x4Toks cid)[p.get cid]'hkP with
  | push f idx =>
    rw [htk] at hIdxP hIdxQ hunbP
    have hpop := totPop_mono hle f
    omega
  | pushAny f idx =>
    rw [htk] at hIdxP hIdxQ hunbP
    have hpop := totPop_mono hle f
    omega
  | pop f idx =>
    rw [htk] at hIdxP hIdxQ hunbP
    have hpush := totPush_mono hle f
    omega
  | evWait mask =>
    rw [htk] at hunbP
    exact x4EvWait_persist hinvP hinv hle heq hkP htk hunbP
  | evSet _ | evClr _ | halt => trivial

/-- Alias of `x4_kahn_progress` for direct deadlock-freedom audit queries. -/
theorem kahn_progress {q : Vec4 Nat} {ev : BitVec 24}
    (hinv : X4OrdInv q ev) (hlt0 : q.e0 < x4TotLen 0) :
    ∃ (cid : CoreId) (hk : q.get cid < (x4Toks cid).length),
      match (x4Toks cid)[q.get cid]'hk with
      | .push f _ | .pushAny f _ =>
        totPush x4InitFifoLens x4Toks q f - totPop x4Toks q f < bioFifoDepth
      | .pop f _ => totPop x4Toks q f < totPush x4InitFifoLens x4Toks q f
      | .evWait mask => (mask &&& ev.zeroExtend 32) ≠ 0#32
      | _ => True :=
  x4_kahn_progress hinv hlt0

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.X25519_4Bio
