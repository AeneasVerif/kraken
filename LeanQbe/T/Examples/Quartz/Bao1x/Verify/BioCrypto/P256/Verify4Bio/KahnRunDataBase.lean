/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core0Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core1Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core2Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.Core3Driver
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.KahnExec
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio.MegaMathBridge

/-!
# Lockstep 4-Core Run Data & Mathematical Verdict Bridge (`P256.Verify4Bio.KahnRunData`)

For ANY valid 40-word `inp : MegaInput`, constructs synchronized run data
`(d0 : C0RunData, d1 : C1RunData, d2 : C2RunData, d3 : C3RunData)` together with a flat
Shamir step trace `atoms : List MegaStepAtom`, proving:
1. All 4 per-core validity predicates (`d0.valid`, `d1.valid`, `d2.valid`, `d3.valid`).
2. `c1HelperLoop` independence from arbitrary initial Core 1 stack words.
3. Lockstep Jacobian affine curve invariant across `megaShamirBuild`:
   `JacWordsRepr outX outY outZ outInf (affAdd (affNMul u1 G_aff) (affNMul u2 Q))`.
4. Exact FIPS 186-4 ECDSA P-256 verdict equivalence:
   `(c0MainSpec d0).2 = MegaExpectedWord inp.sWs inp.rWs inp.zWs inp.qxWs inp.qyWs`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 768

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio

open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Canonical `dP` Witness & Core 1 Helper Op Synthesis -/

/-- Canonical `dP < p256` with `(dP * z) % p256 = 2^600 % p256` via Fermat inversion `fpInv`. -/
noncomputable def mkDPWords (z : L32) : L32 :=
  natToWords32 8 ((2 ^ 600 * fpInv (words32Nat z)) % p256)

theorem mkDPWords_spec {z : L32} (hz1 : 1 ≤ words32Nat z) (hzp : words32Nat z < p256) :
    let dP := mkDPWords z
    dP.length = 8 ∧ words32Nat dP < p256 ∧
    (words32Nat dP * words32Nat z) % p256 = 2 ^ 600 % p256 := by
  have hlt : (2 ^ 600 * fpInv (words32Nat z)) % p256 < p256 := Nat.mod_lt _ p256_pos
  have hlen : (mkDPWords z).length = 8 := natToWords32_length ..
  have hval : words32Nat (mkDPWords z) = (2 ^ 600 * fpInv (words32Nat z)) % p256 :=
    words32Nat_natToWords32_of_lt hlt
  refine ⟨hlen, hval ▸ hlt, ?_⟩
  rw [hval]
  have hne : words32Nat z % p256 ≠ 0 := by rw [Nat.mod_eq_of_lt hzp]; omega
  have hinv : (words32Nat z * fpInv (words32Nat z)) % p256 = 1 := by
    have h := fpDiv_mul_cancel (a := 1) (b := words32Nat z) hne
    unfold fpDiv fpMul at h
    simpa [Nat.one_mul, Nat.mul_comm, Nat.mod_eq_of_lt (by decide : 1 < p256)] using h
  calc ((2 ^ 600 * fpInv (words32Nat z)) % p256 * words32Nat z) % p256
      = (2 ^ 600 * (words32Nat z * fpInv (words32Nat z))) % p256 := by
          rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm (fpInv _) (words32Nat z)]
    _ = (2 ^ 600 * ((words32Nat z * fpInv (words32Nat z)) % p256)) % p256 := by
          rw [Nat.mul_mod_mod]
    _ = 2 ^ 600 % p256 := by rw [hinv, Nat.mul_one]

/-- Canonical dummy Core 1 helper state (used to define `commTr inp 1` independently of `im0`). -/
noncomputable def c1DummySt : C1HelperState :=
  ⟨fun _ => constRPWords, fun _ => constRPWords⟩

/-- Pure list of Core 1 `.mul` helper ops mirroring a Core 0 bytecode program `prog`. -/
noncomputable def c1OpsOfBcProg : List (BitVec 16) → C0Slots → List C1HelperOp
  | [], _ => []
  | hw :: rest, s =>
    match c0BcInstrSpec s hw with
    | none => []
    | some (_, s') =>
      let op := (hw.toNat / 4096) % 16
      let s1 : Fin 8 := ⟨(hw.toNat / 16) % 8, Nat.mod_lt _ (by decide)⟩
      let s2 : Fin 8 := ⟨(hw.toNat / 256) % 8, Nat.mod_lt _ (by decide)⟩
      let cur : List C1HelperOp :=
        if op = 0 then [.mul ((s s1).drop 3) (s s2)]
        else if op = 1 then [.mul ((s s1).drop 3) (s s1)]
        else []
      cur ++ c1OpsOfBcProg rest s'

theorem c1OpsOfBcProg_only_mul (prog : List (BitVec 16)) (s : C0Slots) :
    ∀ op ∈ c1OpsOfBcProg prog s, ∃ a b, op = .mul a b := by
  induction prog generalizing s with
  | nil => intro _ h; cases h
  | cons hw rest ih =>
    unfold c1OpsOfBcProg
    cases hspec : c0BcInstrSpec s hw with
    | none => intro _ h; cases h
    | some res =>
      rcases res with ⟨_, s'⟩
      intro op hop
      rcases List.mem_append.mp hop with h1 | h2
      · by_cases h0 : (hw.toNat / 4096) % 16 = 0
        · rw [ite_eq_left h0] at h1; simp only [List.mem_singleton] at h1; exact ⟨_, _, h1⟩
        · rw [ite_eq_right h0] at h1
          by_cases h1' : (hw.toNat / 4096) % 16 = 1
          · rw [ite_eq_left h1'] at h1; simp only [List.mem_singleton] at h1; exact ⟨_, _, h1⟩
          · rw [ite_eq_right h1'] at h1; cases h1
      · exact ih s' op h2

theorem c1OpsOfBcProg_valid (prog : List (BitVec 16)) (s : C0Slots)
    (hs : ∀ i : Fin 8, (s i).length = 8) :
    ∀ op ∈ c1OpsOfBcProg prog s, op.valid := by
  induction prog generalizing s with
  | nil => intro _ h; cases h
  | cons hw rest ih =>
    unfold c1OpsOfBcProg
    cases hspec : c0BcInstrSpec s hw with
    | none => intro _ h; cases h
    | some res =>
      rcases res with ⟨_, s'⟩
      have hSet : ∀ (d : Fin 8) (v : L32), v.length = 8 → ∀ i : Fin 8,
        (setC0Slot s d v i).length = 8 :=
        fun d v hv i => by unfold setC0Slot; by_cases h : i = d <;> simp [h, hv, hs]
      have hs' : ∀ i : Fin 8, (s' i).length = 8 := by
        unfold c0BcInstrSpec at hspec; dsimp only at hspec
        split at hspec
        · cases hspec
        · split at hspec
          · cases hspec; exact hSet _ _ (natToWords32_length ..)
          · split at hspec
            · cases hspec; exact hSet _ _ (natToWords32_length ..)
            · split at hspec
              · cases hspec; exact hSet _ _ (natToWords32_length ..)
              · cases hspec; exact hSet _ _ (natToWords32_length ..)
      intro op hop
      rcases List.mem_append.mp hop with h1 | h2
      · by_cases h0 : (hw.toNat / 4096) % 16 = 0
        · rw [ite_eq_left h0] at h1; simp only [List.mem_singleton] at h1; subst h1
          exact ⟨by simp [hs], hs _⟩
        · rw [ite_eq_right h0] at h1
          by_cases h1' : (hw.toNat / 4096) % 16 = 1
          · rw [ite_eq_left h1'] at h1; simp only [List.mem_singleton] at h1; subst h1
            exact ⟨by simp [hs], hs _⟩
          · rw [ite_eq_right h1'] at h1; cases h1
      · exact ih s' hs' op h2

noncomputable def c1HelperOpsComm (st : C1HelperState) :
    List C1HelperOp → List BioIoOp × C1HelperState
  | [] => ([], st)
  | op :: rest =>
    let (o1, st1) := c1HelperStepSpec st op
    let (o2, st2) := c1HelperOpsComm st1 rest
    (o1 ++ o2, st2)

theorem c1HelperLoopSpec_eq_opsComm (st : C1HelperState) (ops : List C1HelperOp) :
    c1HelperLoopSpec st ops =
      ((c1HelperOpsComm st ops).1 ++ [.fifoPop 0 0#32], (c1HelperOpsComm st ops).2) := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    unfold c1HelperLoopSpec c1HelperOpsComm
    dsimp only
    rw [ih (c1HelperStepSpec st op).2]
    simp only [List.append_assoc]

theorem c1HelperOpsComm_append (st : C1HelperState) (a b : List C1HelperOp) :
    c1HelperOpsComm st (a ++ b) =
      let r1 := c1HelperOpsComm st a
      let r2 := c1HelperOpsComm r1.2 b
      (r1.1 ++ r2.1, r2.2) := by
  induction a generalizing st with
  | nil => simp [c1HelperOpsComm]
  | cons op tl ih =>
    simp only [List.cons_append, c1HelperOpsComm, ih, List.append_assoc]

theorem c1HelperOpsComm_noOvl_indep (ops : List C1HelperOp)
    (hno : ∀ op ∈ ops, ∀ slot, op ≠ .ldOvl slot) (st₁ st₂ : C1HelperState) :
    (c1HelperOpsComm st₁ ops).1 = (c1HelperOpsComm st₂ ops).1 := by
  induction ops generalizing st₁ st₂ with
  | nil => rfl
  | cons op rest ih =>
    have h1 := hno op List.mem_cons_self
    have h2 : ∀ x ∈ rest, ∀ slot, x ≠ .ldOvl slot := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    cases op with
    | mul _ _ | stXq _ _ | ldConst _ | stOvl _ _ =>
      simp only [c1HelperOpsComm, c1HelperStepSpec]
      exact congrArg (_ ++ ·) (ih h2 _ _)
    | ldOvl slot => exact absurd rfl (h1 slot)

theorem c1HelperOpsComm_onlyMul_state (ops : List C1HelperOp)
    (hmul : ∀ op ∈ ops, ∃ a b, op = .mul a b) (st : C1HelperState) :
    (c1HelperOpsComm st ops).2 = st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
    obtain ⟨a, b, rfl⟩ := hmul op List.mem_cons_self
    simp only [c1HelperOpsComm, c1HelperStepSpec]
    exact ih (fun x hx => hmul x (List.mem_cons_of_mem _ hx)) st

/-- Phase 0B Core 1 helper ops (for both `okCurve = 0#32` and `okCurve = 1#32`). -/
noncomputable def c1P0BOps (qx qy qxM qyM : L32) : List C1HelperOp :=
  [.ldConst ⟨2, by decide⟩,
   .mul (qx.drop 3) constR2PWords,
   .mul (qy.drop 3) constR2PWords,
   .ldConst ⟨3, by decide⟩] ++
  c1OpsOfBcProg c0BcOncurve (c0OnBSlots qxM qyM)

/-- Opaque-slot version of Phase 0C Core 1 helper ops (avoids exponential `let` expansion). -/
noncomputable def c1P0COpsOf (qxM dP : L32)
    (s0 sD sZ0 sZ1 sZ2 sB3 sN3 sB2 sN2 sB1 sN1 : C0Slots) : List C1HelperOp :=
  [.stXq ⟨0, by decide⟩ qxM, .ldConst ⟨1, by decide⟩] ++
  c1OpsOfBcProg c0BcDblu s0 ++
  c1OpsOfBcProg c0BcZaddu sD ++
  [.stOvl ⟨0, by decide⟩ (sZ0 ⟨2, by decide⟩), .stOvl ⟨1, by decide⟩ (sZ0 ⟨3, by decide⟩)] ++
  c1OpsOfBcProg c0BcZaddu sZ0 ++
  [.stOvl ⟨2, by decide⟩ (sZ1 ⟨2, by decide⟩), .stOvl ⟨3, by decide⟩ (sZ1 ⟨3, by decide⟩),
   .stOvl ⟨6, by decide⟩ (sZ1 ⟨5, by decide⟩)] ++
  c1OpsOfBcProg c0BcZaddu sZ1 ++
  [.stOvl ⟨4, by decide⟩ (sZ2 ⟨2, by decide⟩), .stOvl ⟨5, by decide⟩ (sZ2 ⟨3, by decide⟩),
   .stOvl ⟨7, by decide⟩ (sZ2 ⟨5, by decide⟩),
   .ldConst ⟨4, by decide⟩, .mul (dP.drop 3) constInv2PR3Words,
   .ldOvl ⟨4, by decide⟩, .ldOvl ⟨5, by decide⟩] ++
  c1OpsOfBcProg c0BcBwdNorm sB3 ++
  [.stXq ⟨3, by decide⟩ (sN3 ⟨2, by decide⟩),
   .ldOvl ⟨7, by decide⟩, .mul ((sN3 ⟨4, by decide⟩).drop 3) (sZ2 ⟨5, by decide⟩),
   .ldOvl ⟨2, by decide⟩, .ldOvl ⟨3, by decide⟩] ++
  c1OpsOfBcProg c0BcBwdNorm sB2 ++
  [.stXq ⟨2, by decide⟩ (sN2 ⟨2, by decide⟩),
   .ldOvl ⟨6, by decide⟩, .mul ((sN2 ⟨4, by decide⟩).drop 3) (sZ1 ⟨5, by decide⟩),
   .ldOvl ⟨0, by decide⟩, .ldOvl ⟨1, by decide⟩] ++
  c1OpsOfBcProg c0BcBwdNorm sB1 ++
  [.stXq ⟨1, by decide⟩ (sN1 ⟨2, by decide⟩)]

noncomputable def p0cS0 (qxM qyM : L32) (sInit : C0Slots) : C0Slots :=
  setC0Slot (setC0Slot (setC0Slot sInit ⟨0, by decide⟩ qxM) ⟨1, by decide⟩ qyM)
    ⟨2, by decide⟩ constRPWords

noncomputable def p0cSD (s0 : C0Slots) : C0Slots :=
  let rD := (c0BcProgSpec c0BcDblu s0).2
  setC0Slot rD ⟨2, by decide⟩ (rD ⟨6, by decide⟩)

noncomputable def p0cSZ (s : C0Slots) : C0Slots := (c0BcProgSpec c0BcZaddu s).2

noncomputable def p0cSB3 (dP : L32) (sZ2 : C0Slots) : C0Slots :=
  let invZ3 := natToWords32 8 (montMul (words32Nat dP) (words32Nat constInv2PR3Words))
  let sM0 := setC0Slot (setC0Slot sZ2 ⟨5, by decide⟩ constInv2PR3Words) ⟨4, by decide⟩ invZ3
  setC0Slot (setC0Slot sM0 ⟨0, by decide⟩ (sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZ2 ⟨3, by decide⟩)

noncomputable def p0cSN (sB : C0Slots) : C0Slots := (c0BcProgSpec c0BcBwdNorm sB).2

noncomputable def p0cSBNext (sNPrev sZPrev sZCur : C0Slots) : C0Slots :=
  let h := sZPrev ⟨5, by decide⟩
  let invZ := natToWords32 8 (montMul (words32Nat (sNPrev ⟨4, by decide⟩)) (words32Nat h))
  let sM := setC0Slot (setC0Slot sNPrev ⟨5, by decide⟩ h) ⟨4, by decide⟩ invZ
  setC0Slot (setC0Slot sM ⟨0, by decide⟩ (sZCur ⟨2, by decide⟩)) ⟨1, by decide⟩ (sZCur ⟨3,
    by decide⟩)

structure P0CSlots where
  s0 : C0Slots
  sD : C0Slots
  sZ0 : C0Slots
  sZ1 : C0Slots
  sZ2 : C0Slots
  sB3 : C0Slots
  sN3 : C0Slots
  sB2 : C0Slots
  sN2 : C0Slots
  sB1 : C0Slots
  sN1 : C0Slots

noncomputable def mkP0CSlots (qxM qyM dP : L32) (sInit : C0Slots) : P0CSlots :=
  let s0 := p0cS0 qxM qyM sInit
  let sD := p0cSD s0
  let sZ0 := p0cSZ sD
  let sZ1 := p0cSZ sZ0
  let sZ2 := p0cSZ sZ1
  let sB3 := p0cSB3 dP sZ2
  let sN3 := p0cSN sB3
  let sB2 := p0cSBNext sN3 sZ2 sZ1
  let sN2 := p0cSN sB2
  let sB1 := p0cSBNext sN2 sZ1 sZ0
  let sN1 := p0cSN sB1
  ⟨s0, sD, sZ0, sZ1, sZ2, sB3, sN3, sB2, sN2, sB1, sN1⟩

noncomputable def c1P0COpsOfP (qxM dP : L32) (p : P0CSlots) : List C1HelperOp :=
  c1P0COpsOf qxM dP p.s0 p.sD p.sZ0 p.sZ1 p.sZ2 p.sB3 p.sN3 p.sB2 p.sN2 p.sB1 p.sN1

/-- Phase 0C Core 1 helper ops matching `c0Phase0CSpec`. -/
noncomputable def c1P0COps (qxM qyM dP : L32) (sInit : C0Slots) : List C1HelperOp :=
  c1P0COpsOfP qxM dP (mkP0CSlots qxM qyM dP sInit)

/-- Phase 2 Core 1 helper ops matching `c0Phase2Spec r x1 z1 isInf` (ZERO `.ldOvl`!). -/
noncomputable def c1P2Ops (r x1 z1 : L32) (isInf : Bool) : List C1HelperOp :=
  if isInf then []
  else if words32Nat z1 = 0 then []
  else
    let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
    let rM := natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords))
    let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
    let pre : List C1HelperOp :=
      [.mul (z1.drop 3) z1, .ldConst ⟨2, by decide⟩,
       .mul (r.drop 3) constR2PWords, .mul (rM.drop 3) zsq]
    if rZ2 = x1 then pre
    else
      let rPlusN := natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)
      if words32Nat r + n256 ≥ 2 ^ 256 then pre
      else
        let mid := pre ++ [.ldConst ⟨0, by decide⟩]
        if words32Nat rPlusN < p256 then
          let r2M := natToWords32 8 (montMul (words32Nat rPlusN) (words32Nat constR2PWords))
          mid ++ [.mul (rPlusN.drop 3) constR2PWords, .mul (r2M.drop 3) zsq]
        else mid

theorem c1P2Ops_noOvl (r x1 z1 : L32) (isInf : Bool) :
    ∀ op ∈ c1P2Ops r x1 z1 isInf, ∀ slot, op ≠ .ldOvl slot := by
  unfold c1P2Ops
  cases isInf with
  | true => intro _ h; simp only [↓reduceIte] at h; cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz : words32Nat z1 = 0
    · rw [ite_eq_left hz]; intro _ h; cases h
    · rw [ite_eq_right hz]
      let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
      let rM := natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords))
      let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
      let pre : List C1HelperOp :=
        [.mul (z1.drop 3) z1, .ldConst ⟨2, by decide⟩,
         .mul (r.drop 3) constR2PWords, .mul (rM.drop 3) zsq]
      have hPreNo : ∀ op ∈ pre, ∀ slot, op ≠ .ldOvl slot := fun op h slot => by
        simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl <;> intro hc <;> cases hc
      change ∀ op ∈ (if rZ2 = x1 then pre else _), ∀ slot, op ≠ .ldOvl slot
      by_cases h1 : rZ2 = x1
      · rw [ite_eq_left h1]; exact hPreNo
      · rw [ite_eq_right h1]
        by_cases h2 : words32Nat r + n256 ≥ 2 ^ 256
        · rw [ite_eq_left h2]; exact hPreNo
        · rw [ite_eq_right h2]
          by_cases h3 : words32Nat (natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)) < p256
          · rw [ite_eq_left h3]; intro op h slot
            rcases List.mem_append.mp h with h12 | h34
            · rcases List.mem_append.mp h12 with hp | hl
              · exact hPreNo op hp slot
              · simp only [List.mem_singleton] at hl; subst hl; intro hc; cases hc
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h34
              rcases h34 with rfl | rfl <;> intro hc <;> cases hc
          · rw [ite_eq_right h3]; intro op h slot
            rcases List.mem_append.mp h with hp | hl
            · exact hPreNo op hp slot
            · simp only [List.mem_singleton] at hl; subst hl; intro hc; cases hc

theorem c1P2Ops_valid {r x1 z1 : L32} {isInf : Bool} (hr : r.length = 8) (hz : z1.length = 8) :
    ∀ op ∈ c1P2Ops r x1 z1 isInf, op.valid := by
  have hR2 : constR2PWords.length = 8 := by decide
  unfold c1P2Ops
  cases isInf with
  | true => intro _ h; simp only [↓reduceIte] at h; cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz0 : words32Nat z1 = 0
    · rw [ite_eq_left hz0]; intro _ h; cases h
    · rw [ite_eq_right hz0]
      let zsq := natToWords32 8 (montMul (words32Nat z1) (words32Nat z1))
      let rM := natToWords32 8 (montMul (words32Nat r) (words32Nat constR2PWords))
      let rZ2 := natToWords32 8 (montMul (words32Nat rM) (words32Nat zsq))
      let pre : List C1HelperOp :=
        [.mul (z1.drop 3) z1, .ldConst ⟨2, by decide⟩,
         .mul (r.drop 3) constR2PWords, .mul (rM.drop 3) zsq]
      have hPreV : ∀ op ∈ pre, op.valid := fun op h => by
        simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨by simp [hz], hz⟩
        · trivial
        · exact ⟨by simp [hr], hR2⟩
        · exact ⟨by simp [rM, natToWords32_length], natToWords32_length ..⟩
      change ∀ op ∈ (if rZ2 = x1 then pre else _), op.valid
      by_cases h1 : rZ2 = x1
      · rw [ite_eq_left h1]; exact hPreV
      · rw [ite_eq_right h1]
        by_cases h2 : words32Nat r + n256 ≥ 2 ^ 256
        · rw [ite_eq_left h2]; exact hPreV
        · rw [ite_eq_right h2]
          by_cases h3 : words32Nat (natToWords32 8 ((words32Nat r + n256) % 2 ^ 256)) < p256
          · rw [ite_eq_left h3]; intro op h
            rcases List.mem_append.mp h with h12 | h34
            · rcases List.mem_append.mp h12 with hp | hl
              · exact hPreV op hp
              · simp only [List.mem_singleton] at hl; subst hl; trivial
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h34
              rcases h34 with rfl | rfl
              · exact ⟨by rw [List.length_drop, natToWords32_length], hR2⟩
              · exact ⟨by rw [List.length_drop, natToWords32_length], natToWords32_length ..⟩
          · rw [ite_eq_right h3]; intro op h
            rcases List.mem_append.mp h with hp | hl
            · exact hPreV op hp
            · simp only [List.mem_singleton] at hl; subst hl; trivial

theorem c1P0BOps_valid {qx qy qxM qyM : L32} (hqx : qx.length = 8) (hqy : qy.length = 8)
    (hqxM : qxM.length = 8) (hqyM : qyM.length = 8) :
    ∀ op ∈ c1P0BOps qx qy qxM qyM, op.valid := by
  have hR2 : constR2PWords.length = 8 := by decide
  have hB : constBMontWords.length = 8 := by decide
  intro op h
  rcases List.mem_append.mp h with h1 | h2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨by simp [hqx], hR2⟩
    · exact ⟨by simp [hqy], hR2⟩
    · trivial
  · refine c1OpsOfBcProg_valid c0BcOncurve (c0OnBSlots qxM qyM) (fun ⟨k, hk⟩ => ?_) op h2
    match k, hk with
    | 0, _ => exact hqxM
    | 1, _ => exact hqyM
    | 2, _ => exact hB
    | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact hR2

theorem krd_c0BcProgSpec_len (prog : List (BitVec 16)) (s : C0Slots)
    (hs : ∀ i : Fin 8, (s i).length = 8) :
    ∀ i : Fin 8, ((c0BcProgSpec prog s).2 i).length = 8 := by
  induction prog generalizing s with
  | nil => exact hs
  | cons hw rest ih =>
    unfold c0BcProgSpec
    cases hspec : c0BcInstrSpec s hw with
    | none => exact hs
    | some res =>
      rcases res with ⟨_, s'⟩
      have hSet : ∀ (d : Fin 8) (v : L32), v.length = 8 → ∀ i : Fin 8,
        (setC0Slot s d v i).length = 8 :=
        fun d v hv i => by unfold setC0Slot; by_cases h : i = d <;> simp [h, hv, hs]
      refine ih s' ?_
      unfold c0BcInstrSpec at hspec; dsimp only at hspec
      split at hspec
      · cases hspec
      · split at hspec
        · cases hspec; exact hSet _ _ (natToWords32_length ..)
        · split at hspec
          · cases hspec; exact hSet _ _ (natToWords32_length ..)
          · split at hspec
            · cases hspec; exact hSet _ _ (natToWords32_length ..)
            · cases hspec; exact hSet _ _ (natToWords32_length ..)

private theorem c1P0COpsOf_valid {qxM dP : L32}
    {s0 sD sZ0 sZ1 sZ2 sB3 sN3 sB2 sN2 sB1 sN1 : C0Slots}
    (hqxM : qxM.length = 8) (hdP : dP.length = 8)
    (hs0 : ∀ i, (s0 i).length = 8) (hsD : ∀ i, (sD i).length = 8)
    (hsZ0 : ∀ i, (sZ0 i).length = 8) (hsZ1 : ∀ i, (sZ1 i).length = 8)
    (hsZ2 : ∀ i, (sZ2 i).length = 8) (hsB3 : ∀ i, (sB3 i).length = 8)
    (hsN3 : ∀ i, (sN3 i).length = 8) (hsB2 : ∀ i, (sB2 i).length = 8)
    (hsN2 : ∀ i, (sN2 i).length = 8) (hsB1 : ∀ i, (sB1 i).length = 8)
    (hsN1 : ∀ i, (sN1 i).length = 8) :
    ∀ op ∈ c1P0COpsOf qxM dP s0 sD sZ0 sZ1 sZ2 sB3 sN3 sB2 sN2 sB1 sN1, op.valid := by
  have hI3 : constInv2PR3Words.length = 8 := by decide
  intro op hop
  unfold c1P0COpsOf at hop
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with (((((((((((((rfl | rfl) | h1) | h2) | (rfl | rfl)) | h3) |
    (rfl | rfl | rfl)) | h4) |
    (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | h5) | (rfl | rfl | rfl | rfl | rfl)) | h6) |
    (rfl | rfl | rfl | rfl | rfl)) | h7) | rfl
  · exact hqxM
  · trivial
  · exact c1OpsOfBcProg_valid _ _ hs0 op h1
  · exact c1OpsOfBcProg_valid _ _ hsD op h2
  · exact hsZ0 _
  · exact hsZ0 _
  · exact c1OpsOfBcProg_valid _ _ hsZ0 op h3
  · exact hsZ1 _
  · exact hsZ1 _
  · exact hsZ1 _
  · exact c1OpsOfBcProg_valid _ _ hsZ1 op h4
  · exact hsZ2 _
  · exact hsZ2 _
  · exact hsZ2 _
  · trivial
  · exact ⟨by simp [hdP], hI3⟩
  · trivial
  · trivial
  · exact c1OpsOfBcProg_valid _ _ hsB3 op h5
  · exact hsN3 _
  · trivial
  · exact ⟨by simp [hsN3], hsZ2 _⟩
  · trivial
  · trivial
  · exact c1OpsOfBcProg_valid _ _ hsB2 op h6
  · exact hsN2 _
  · trivial
  · exact ⟨by simp [hsN2], hsZ1 _⟩
  · trivial
  · trivial
  · exact c1OpsOfBcProg_valid _ _ hsB1 op h7
  · exact hsN1 _

private theorem setC0Slot_len {s : C0Slots} {d : Fin 8} {v : L32}
    (hs : ∀ i, (s i).length = 8) (hv : v.length = 8) :
    ∀ i, (setC0Slot s d v i).length = 8 := fun i => by
  unfold setC0Slot; by_cases h : i = d <;> simp [h, hv, hs]

private theorem p0cS0_len {qxM qyM : L32} {sInit : C0Slots}
    (hqx : qxM.length = 8) (hqy : qyM.length = 8) (hs : ∀ i, (sInit i).length = 8) :
    ∀ i, (p0cS0 qxM qyM sInit i).length = 8 :=
  setC0Slot_len (setC0Slot_len (setC0Slot_len hs hqx) hqy) (by decide)

private theorem p0cSD_len {s0 : C0Slots} (hs : ∀ i, (s0 i).length = 8) :
    ∀ i, (p0cSD s0 i).length = 8 :=
  let hD := krd_c0BcProgSpec_len c0BcDblu s0 hs
  setC0Slot_len hD (hD _)

private theorem p0cSZ_len {s : C0Slots} (hs : ∀ i, (s i).length = 8) :
    ∀ i, (p0cSZ s i).length = 8 := krd_c0BcProgSpec_len c0BcZaddu s hs

private theorem p0cSB3_len {dP : L32} {sZ2 : C0Slots} (hs : ∀ i, (sZ2 i).length = 8) :
    ∀ i, (p0cSB3 dP sZ2 i).length = 8 :=
  setC0Slot_len
    (setC0Slot_len
      (setC0Slot_len (setC0Slot_len hs (by decide)) (natToWords32_length ..))
      (hs _))
    (hs _)

private theorem p0cSN_len {sB : C0Slots} (hs : ∀ i, (sB i).length = 8) :
    ∀ i, (p0cSN sB i).length = 8 := krd_c0BcProgSpec_len c0BcBwdNorm sB hs

private theorem p0cSBNext_len {sN sZP sZC : C0Slots}
    (hN : ∀ i, (sN i).length = 8) (hZP : ∀ i, (sZP i).length = 8) (hZC : ∀ i, (sZC i).length = 8) :
    ∀ i, (p0cSBNext sN sZP sZC i).length = 8 :=
  setC0Slot_len
    (setC0Slot_len
      (setC0Slot_len (setC0Slot_len hN (hZP _)) (natToWords32_length ..))
      (hZC _))
    (hZC _)

theorem mkP0CSlots_len {qxM qyM dP : L32} {sInit : C0Slots}
    {p : P0CSlots} (hp : p = mkP0CSlots qxM qyM dP sInit)
    (hqxM : qxM.length = 8) (hqyM : qyM.length = 8)
    (hsInit : ∀ i : Fin 8, (sInit i).length = 8) :
    (∀ i, (p.s0 i).length = 8) ∧ (∀ i, (p.sD i).length = 8) ∧
    (∀ i, (p.sZ0 i).length = 8) ∧ (∀ i, (p.sZ1 i).length = 8) ∧
    (∀ i, (p.sZ2 i).length = 8) ∧ (∀ i, (p.sB3 i).length = 8) ∧
    (∀ i, (p.sN3 i).length = 8) ∧ (∀ i, (p.sB2 i).length = 8) ∧
    (∀ i, (p.sN2 i).length = 8) ∧ (∀ i, (p.sB1 i).length = 8) ∧
    (∀ i, (p.sN1 i).length = 8) := by
  subst hp
  have hs0 := p0cS0_len hqxM hqyM hsInit
  have hsD := p0cSD_len hs0
  have hZ0 := p0cSZ_len hsD
  have hZ1 := p0cSZ_len hZ0
  have hZ2 := p0cSZ_len hZ1
  have hsB3 := p0cSB3_len (dP := dP) hZ2
  have hN3 := p0cSN_len hsB3
  have hsB2 := p0cSBNext_len hN3 hZ2 hZ1
  have hN2 := p0cSN_len hsB2
  have hsB1 := p0cSBNext_len hN2 hZ1 hZ0
  have hN1 := p0cSN_len hsB1
  exact ⟨hs0, hsD, hZ0, hZ1, hZ2, hsB3, hN3, hsB2, hN2, hsB1, hN1⟩

theorem c1P0COps_valid {qxM qyM dP : L32} {sInit : C0Slots}
    (hqxM : qxM.length = 8) (hqyM : qyM.length = 8) (hdP : dP.length = 8)
    (hsInit : ∀ i : Fin 8, (sInit i).length = 8) :
    ∀ op ∈ c1P0COps qxM qyM dP sInit, op.valid := by
  have hL := mkP0CSlots_len (dP := dP) rfl hqxM hqyM hsInit
  exact c1P0COpsOf_valid hqxM hdP hL.1 hL.2.1 hL.2.2.1 hL.2.2.2.1 hL.2.2.2.2.1
    hL.2.2.2.2.2.1 hL.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.2.1
    hL.2.2.2.2.2.2.2.2.2.1 hL.2.2.2.2.2.2.2.2.2.2

private def c1OpsOvlCov (cov : Fin 8 → Bool) : List C1HelperOp → Bool
  | [] => true
  | .stOvl slot _ :: rest => c1OpsOvlCov (fun j => if j = slot then true else cov j) rest
  | .ldOvl slot :: rest => cov slot && c1OpsOvlCov cov rest
  | _ :: rest => c1OpsOvlCov cov rest

private theorem c1HelperOpsComm_cov_indep (ops : List C1HelperOp) :
    ∀ (cov : Fin 8 → Bool) (st₁ st₂ : C1HelperState),
      c1OpsOvlCov cov ops = true →
      (∀ j : Fin 8, cov j = true → st₁.ovl j = st₂.ovl j) →
      (c1HelperOpsComm st₁ ops).1 = (c1HelperOpsComm st₂ ops).1 := by
  induction ops with
  | nil => intro _ _ _ _ _; rfl
  | cons op rest ih =>
    intro cov st₁ st₂ hcov hag
    cases op with
    | mul _ _ | ldConst _ =>
      simp only [c1HelperOpsComm, c1HelperStepSpec]
      exact congrArg (_ ++ ·) (ih cov _ _ hcov hag)
    | stXq idx ws =>
      simp only [c1HelperOpsComm, c1HelperStepSpec]
      exact congrArg (_ ++ ·) (ih cov
        { st₁ with tblXQ := fun j => if j = idx then ws else st₁.tblXQ j }
        { st₂ with tblXQ := fun j => if j = idx then ws else st₂.tblXQ j } hcov hag)
    | stOvl slot ws =>
      dsimp only [c1OpsOvlCov] at hcov
      simp only [c1HelperOpsComm, c1HelperStepSpec]
      refine congrArg (_ ++ ·) (ih (fun j => if j = slot then true else cov j) _ _ hcov ?_)
      intro j hj; dsimp only at hj ⊢; by_cases hjs : j = slot
      · simp [hjs]
      · simp only [hjs, ↓reduceIte] at hj ⊢; exact hag j hj
    | ldOvl slot =>
      simp only [c1OpsOvlCov, Bool.and_eq_true] at hcov
      simp only [c1HelperOpsComm, c1HelperStepSpec, hag slot hcov.1]
      exact congrArg (_ ++ ·) (ih cov _ _ hcov.2 hag)

private theorem c1OpsOvlCov_onlyMul_append (ops rest : List C1HelperOp)
    (hmul : ∀ op ∈ ops, ∃ a b, op = .mul a b) (cov : Fin 8 → Bool) :
    c1OpsOvlCov cov (ops ++ rest) = c1OpsOvlCov cov rest := by
  induction ops with
  | nil => rfl
  | cons op tl ih =>
    obtain ⟨a, b, rfl⟩ := hmul op List.mem_cons_self
    exact ih (fun x hx => hmul x (List.mem_cons_of_mem _ hx))

private theorem c1P0COpsOf_state_indep (qxM dP : L32)
    (s0 sD sZ0 sZ1 sZ2 sB3 sN3 sB2 sN2 sB1 sN1 : C0Slots) (st₁ st₂ : C1HelperState) :
    let ops := c1P0COpsOf qxM dP s0 sD sZ0 sZ1 sZ2 sB3 sN3 sB2 sN2 sB1 sN1
    (c1HelperOpsComm st₁ ops).1 = (c1HelperOpsComm st₂ ops).1 ∧
    (c1HelperOpsComm st₁ ops).2.tblXQ = fun j : Fin 4 =>
      match j.val with
      | 0 => qxM | 1 => sN1 ⟨2, by decide⟩ | 2 => sN2 ⟨2, by decide⟩ | _ => sN3 ⟨2, by decide⟩ := by
  have hcov : c1OpsOvlCov (fun _ => false)
      (c1P0COpsOf qxM dP s0 sD sZ0 sZ1 sZ2 sB3 sN3 sB2 sN2 sB1 sN1) = true := by
    unfold c1P0COpsOf
    simp only [List.append_assoc, List.cons_append, List.nil_append, c1OpsOvlCov,
      c1OpsOvlCov_onlyMul_append _ _ (c1OpsOfBcProg_only_mul _ _), Fin.mk.injEq,
      Nat.reduceEqDiff, ↓reduceIte, Bool.true_and]
  refine ⟨c1HelperOpsComm_cov_indep _ (fun _ => false) st₁ st₂ hcov (fun _ h => by cases h), ?_⟩
  unfold c1P0COpsOf
  simp only [c1HelperOpsComm_append, c1HelperOpsComm, c1HelperStepSpec,
    c1HelperOpsComm_onlyMul_state _ (c1OpsOfBcProg_only_mul _ _)]
  funext ⟨k, hk⟩
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp

noncomputable def c0Phase0COpsOf (qxM qyM dP u1 u2 : L32) (p : P0CSlots) : List BioIoOp :=
  let h2 := p.sZ1 ⟨5, by decide⟩
  let h3 := p.sZ2 ⟨5, by decide⟩
  [.fifoPush 0 3#32, .fifoPush 0 0#32] ++ qxM.map (.fifoPush 0) ++ qyM.map (.fifoPush 2) ++
  c0FetchComm 4#32 1#32 constRPWords ++ (c0BcProgSpec c0BcDblu p.s0).1 ++
  (c0BcProgSpec c0BcZaddu p.sD).1 ++
    c0StOvlComm 0#32 (p.sZ0 ⟨2, by decide⟩) ++ c0StOvlComm 1#32 (p.sZ0 ⟨3, by decide⟩) ++
  (c0BcProgSpec c0BcZaddu p.sZ0).1 ++
    c0StOvlComm 2#32 (p.sZ1 ⟨2, by decide⟩) ++ c0StOvlComm 3#32 (p.sZ1 ⟨3, by decide⟩) ++
    c0StOvlComm 6#32 h2 ++
  (c0BcProgSpec c0BcZaddu p.sZ1).1 ++
    c0StOvlComm 4#32 (p.sZ2 ⟨2, by decide⟩) ++ c0StOvlComm 5#32 (p.sZ2 ⟨3, by decide⟩) ++
    c0StOvlComm 7#32 h3 ++
  (p.sZ2 ⟨4, by decide⟩).map (.fifoPush 2) ++ dP.map (.fifoPop 3) ++
  c0FetchComm 4#32 4#32 constInv2PR3Words ++ c0P0MulComm dP constInv2PR3Words ++
  c0FetchComm 6#32 4#32 (p.sZ2 ⟨2, by decide⟩) ++ c0FetchComm 6#32 5#32 (p.sZ2 ⟨3, by decide⟩) ++
    (c0BcProgSpec c0BcBwdNorm p.sB3).1 ++
    [.fifoPush 0 3#32, .fifoPush 0 3#32] ++
    (p.sN3 ⟨2, by decide⟩).map (.fifoPush 0) ++ (p.sN3 ⟨3, by decide⟩).map (.fifoPush 2) ++
    c0FetchComm 6#32 7#32 h3 ++ c0P0MulComm (p.sN3 ⟨4, by decide⟩) h3 ++
  c0FetchComm 6#32 2#32 (p.sZ1 ⟨2, by decide⟩) ++ c0FetchComm 6#32 3#32 (p.sZ1 ⟨3, by decide⟩) ++
    (c0BcProgSpec c0BcBwdNorm p.sB2).1 ++
    [.fifoPush 0 3#32, .fifoPush 0 2#32] ++
    (p.sN2 ⟨2, by decide⟩).map (.fifoPush 0) ++ (p.sN2 ⟨3, by decide⟩).map (.fifoPush 2) ++
    c0FetchComm 6#32 6#32 h2 ++ c0P0MulComm (p.sN2 ⟨4, by decide⟩) h2 ++
  c0FetchComm 6#32 0#32 (p.sZ0 ⟨2, by decide⟩) ++ c0FetchComm 6#32 1#32 (p.sZ0 ⟨3, by decide⟩) ++
    (c0BcProgSpec c0BcBwdNorm p.sB1).1 ++
    [.fifoPush 0 3#32, .fifoPush 0 1#32] ++
    (p.sN1 ⟨2, by decide⟩).map (.fifoPush 0) ++ (p.sN1 ⟨3, by decide⟩).map (.fifoPush 2) ++
  u1.map (.fifoPop 3) ++ u2.map (.fifoPop 3) ++
  [.fifoPush 0 0#32, .fifoPush 0 1#32] ++ u1.map (.fifoPush 0) ++ u2.map (.fifoPush 0) ++
  c0WaitComm

theorem c0Phase0CSpec_eq_mkP0CSlots_full (qxM qyM dP u1 u2 : L32) (sInit : C0Slots)
    (p : P0CSlots) (hp : p = mkP0CSlots qxM qyM dP sInit) :
    c0Phase0CSpec qxM qyM dP u1 u2 sInit =
      (c0Phase0COpsOf qxM qyM dP u1 u2 p,
       p.sZ2 ⟨4, by decide⟩,
       p.sN3 ⟨2, by decide⟩, p.sN3 ⟨3, by decide⟩,
       p.sN2 ⟨2, by decide⟩, p.sN2 ⟨3, by decide⟩,
       p.sN1 ⟨2, by decide⟩, p.sN1 ⟨3, by decide⟩) := by
  subst hp
  let p := mkP0CSlots qxM qyM dP sInit
  change c0Phase0CSpec qxM qyM dP u1 u2 sInit =
    (c0Phase0COpsOf qxM qyM dP u1 u2 p,
     p.sZ2 ⟨4, by decide⟩,
     p.sN3 ⟨2, by decide⟩, p.sN3 ⟨3, by decide⟩,
     p.sN2 ⟨2, by decide⟩, p.sN2 ⟨3, by decide⟩,
     p.sN1 ⟨2, by decide⟩, p.sN1 ⟨3, by decide⟩)
  unfold c0Phase0CSpec
  extract_lets s0 rDblu sD rZ0 rZ1 rZ2 zFinal invZ3 sM0 sB3 rN3 x7Q y7Q h3
    invZ2 sM2 sB2 rN2 x5Q y5Q h2 invZ1 sM1 sB1 rN1 x3Q y3Q ops
  have es0 : s0 = p.s0 := rfl
  have erD : rDblu = c0BcProgSpec c0BcDblu p.s0 := congrArg (c0BcProgSpec c0BcDblu) es0
  have esD : sD = p.sD := by
    change setC0Slot rDblu.2 ⟨2, by decide⟩ (rDblu.2 ⟨6, by decide⟩) =
      setC0Slot (c0BcProgSpec c0BcDblu p.s0).2 ⟨2, by decide⟩ ((c0BcProgSpec c0BcDblu p.s0).2 ⟨6,
        by decide⟩)
    rw [erD]
  have erZ0 : rZ0 = c0BcProgSpec c0BcZaddu p.sD := congrArg (c0BcProgSpec c0BcZaddu) esD
  have esZ0 : rZ0.2 = p.sZ0 := congrArg Prod.snd erZ0
  have erZ1 : rZ1 = c0BcProgSpec c0BcZaddu p.sZ0 := congrArg (c0BcProgSpec c0BcZaddu) esZ0
  have esZ1 : rZ1.2 = p.sZ1 := congrArg Prod.snd erZ1
  have erZ2 : rZ2 = c0BcProgSpec c0BcZaddu p.sZ1 := congrArg (c0BcProgSpec c0BcZaddu) esZ1
  have esZ2 : rZ2.2 = p.sZ2 := congrArg Prod.snd erZ2
  have eh3 : h3 = p.sZ2 ⟨5, by decide⟩ := congrFun esZ2 ⟨5, by decide⟩
  have eh2 : h2 = p.sZ1 ⟨5, by decide⟩ := congrFun esZ1 ⟨5, by decide⟩
  have esB3 : sB3 = p.sB3 := by
    change setC0Slot (setC0Slot (setC0Slot (setC0Slot rZ2.2 ⟨5, by decide⟩ constInv2PR3Words)
        ⟨4, by decide⟩ invZ3) ⟨0, by decide⟩ (rZ2.2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (rZ2.2 ⟨3,
          by decide⟩) =
      setC0Slot (setC0Slot (setC0Slot (setC0Slot p.sZ2 ⟨5, by decide⟩ constInv2PR3Words)
        ⟨4, by decide⟩ invZ3) ⟨0, by decide⟩ (p.sZ2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (p.sZ2 ⟨3,
          by decide⟩)
    rw [esZ2]
  have erN3 : rN3 = c0BcProgSpec c0BcBwdNorm p.sB3 := congrArg (c0BcProgSpec c0BcBwdNorm) esB3
  have esN3 : rN3.2 = p.sN3 := congrArg Prod.snd erN3
  have esB2 : sB2 = p.sB2 := by
    change setC0Slot (setC0Slot (setC0Slot (setC0Slot rN3.2 ⟨5, by decide⟩ h3)
        ⟨4, by decide⟩ (natToWords32 8 (montMul (words32Nat (rN3.2 ⟨4,
          by decide⟩)) (words32Nat h3))))
        ⟨0, by decide⟩ (rZ1.2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (rZ1.2 ⟨3, by decide⟩) =
      setC0Slot (setC0Slot (setC0Slot (setC0Slot p.sN3 ⟨5, by decide⟩ (p.sZ2 ⟨5, by decide⟩))
        ⟨4, by decide⟩ (natToWords32 8 (montMul (words32Nat (p.sN3 ⟨4,
          by decide⟩)) (words32Nat (p.sZ2 ⟨5, by decide⟩)))))
        ⟨0, by decide⟩ (p.sZ1 ⟨2, by decide⟩)) ⟨1, by decide⟩ (p.sZ1 ⟨3, by decide⟩)
    rw [esN3, eh3, esZ1]
  have erN2 : rN2 = c0BcProgSpec c0BcBwdNorm p.sB2 := congrArg (c0BcProgSpec c0BcBwdNorm) esB2
  have esN2 : rN2.2 = p.sN2 := congrArg Prod.snd erN2
  have esB1 : sB1 = p.sB1 := by
    change setC0Slot (setC0Slot (setC0Slot (setC0Slot rN2.2 ⟨5, by decide⟩ h2)
        ⟨4, by decide⟩ (natToWords32 8 (montMul (words32Nat (rN2.2 ⟨4,
          by decide⟩)) (words32Nat h2))))
        ⟨0, by decide⟩ (rZ0.2 ⟨2, by decide⟩)) ⟨1, by decide⟩ (rZ0.2 ⟨3, by decide⟩) =
      setC0Slot (setC0Slot (setC0Slot (setC0Slot p.sN2 ⟨5, by decide⟩ (p.sZ1 ⟨5, by decide⟩))
        ⟨4, by decide⟩ (natToWords32 8 (montMul (words32Nat (p.sN2 ⟨4,
          by decide⟩)) (words32Nat (p.sZ1 ⟨5, by decide⟩)))))
        ⟨0, by decide⟩ (p.sZ0 ⟨2, by decide⟩)) ⟨1, by decide⟩ (p.sZ0 ⟨3, by decide⟩)
    rw [esN2, eh2, esZ0]
  have erN1 : rN1 = c0BcProgSpec c0BcBwdNorm p.sB1 := congrArg (c0BcProgSpec c0BcBwdNorm) esB1
  have esN1 : rN1.2 = p.sN1 := congrArg Prod.snd erN1
  have hzF : zFinal = p.sZ2 ⟨4, by decide⟩ := congrFun esZ2 ⟨4, by decide⟩
  have hx7 : x7Q = p.sN3 ⟨2, by decide⟩ := congrFun esN3 ⟨2, by decide⟩
  have hy7 : y7Q = p.sN3 ⟨3, by decide⟩ := congrFun esN3 ⟨3, by decide⟩
  have hx5 : x5Q = p.sN2 ⟨2, by decide⟩ := congrFun esN2 ⟨2, by decide⟩
  have hy5 : y5Q = p.sN2 ⟨3, by decide⟩ := congrFun esN2 ⟨3, by decide⟩
  have hx3 : x3Q = p.sN1 ⟨2, by decide⟩ := congrFun esN1 ⟨2, by decide⟩
  have hy3 : y3Q = p.sN1 ⟨3, by decide⟩ := congrFun esN1 ⟨3, by decide⟩
  have hops : ops = c0Phase0COpsOf qxM qyM dP u1 u2 p := by
    dsimp only [ops, c0Phase0COpsOf]
    rw [congrArg Prod.fst erD, congrArg Prod.fst erZ0, congrArg Prod.fst erZ1,
      congrArg Prod.fst erZ2,
      congrArg Prod.fst erN3, congrArg Prod.fst erN2, congrArg Prod.fst erN1,
      esZ0, esZ1, esZ2, esN3, esN2, hzF, hx7, hy7, hx5, hy5, hx3, hy3, eh2, eh3]
  rw [hops, hzF, hx7, hy7, hx5, hy5, hx3, hy3]

theorem c0Phase0CSpec_eq_mkP0CSlots (qxM qyM dP u1 u2 : L32) (sInit : C0Slots)
    (p : P0CSlots) (hp : p = mkP0CSlots qxM qyM dP sInit) :
    let r0c := c0Phase0CSpec qxM qyM dP u1 u2 sInit
    r0c.2.1 = p.sZ2 ⟨4, by decide⟩ ∧
    r0c.2.2.1 = p.sN3 ⟨2, by decide⟩ ∧ r0c.2.2.2.1 = p.sN3 ⟨3, by decide⟩ ∧
    r0c.2.2.2.2.1 = p.sN2 ⟨2, by decide⟩ ∧ r0c.2.2.2.2.2.1 = p.sN2 ⟨3, by decide⟩ ∧
    r0c.2.2.2.2.2.2.1 = p.sN1 ⟨2, by decide⟩ ∧ r0c.2.2.2.2.2.2.2 = p.sN1 ⟨3, by decide⟩ := by
  dsimp only
  rw [c0Phase0CSpec_eq_mkP0CSlots_full qxM qyM dP u1 u2 sInit p hp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c1P0COpsOfP_state_indep (qxM dP : L32) (p : P0CSlots) (st₁ st₂ : C1HelperState) :
    let ops := c1P0COpsOfP qxM dP p
    (c1HelperOpsComm st₁ ops).1 = (c1HelperOpsComm st₂ ops).1 ∧
    (c1HelperOpsComm st₁ ops).2.tblXQ = fun j : Fin 4 =>
      match j.val with
      | 0 => qxM | 1 => p.sN1 ⟨2, by decide⟩ | 2 => p.sN2 ⟨2, by decide⟩ | _ =>
          p.sN3 ⟨2, by decide⟩ := by
  intro ops
  have hops : ops = c1P0COpsOf qxM dP p.s0 p.sD p.sZ0 p.sZ1 p.sZ2 p.sB3 p.sN3 p.sB2 p.sN2 p.sB1
    p.sN1 := rfl
  rw [hops]
  exact c1P0COpsOf_state_indep qxM dP p.s0 p.sD p.sZ0 p.sZ1 p.sZ2 p.sB3 p.sN3 p.sB2 p.sN2 p.sB1
    p.sN1 st₁ st₂

theorem c1P0COps_state_indep (qxM qyM dP : L32) (sInit : C0Slots)
    (p : P0CSlots) (hp : p = mkP0CSlots qxM qyM dP sInit) (st₁ st₂ : C1HelperState) :
    let ops := c1P0COps qxM qyM dP sInit
    (c1HelperOpsComm st₁ ops).1 = (c1HelperOpsComm st₂ ops).1 ∧
    (c1HelperOpsComm st₁ ops).2.tblXQ = fun j : Fin 4 =>
      match j.val with
      | 0 => qxM | 1 => p.sN1 ⟨2, by decide⟩ | 2 => p.sN2 ⟨2, by decide⟩ | _ =>
          p.sN3 ⟨2, by decide⟩ := by
  intro ops
  have hops : ops = c1P0COpsOfP qxM dP p := by rw [hp]; rfl
  rw [hops]
  exact c1P0COpsOfP_state_indep qxM dP p st₁ st₂

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify4Bio
