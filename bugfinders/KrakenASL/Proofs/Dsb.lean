module

public import KrakenASL.Proofs.Barriers

/-! # DSB: a no-op, for Kraken and for the spec

Kraken models `DSB` as a no-op pending its memory model (Kraken issue #353), as it does `DMB`
(`Barriers.lean`): the theorems are about one instruction run by a single agent (`GAPS.md`,
GAP-14), where the completion of other observers' accesses cannot be seen.

The spec's `DSB` decodes the accesses and the domain it orders from `CRm`, and calls
`DataSynchronizationBarrier`, which does nothing. `CRm` 0000 and 0100 would make it `SSBB` or
`PSSBB`; Kraken's options never give them (`encodeBarrier`). Before the barrier, with FEAT_XS
implemented, the spec computes the barrier's nXS qualifier, at EL0 from `HCRX_EL2` when
`IsHCRXEL2Enabled`. That queries the configuration: with FEAT_HCX, `ELUsingAArch32(EL2)`, which
asserts that EL2 exists (`ELStateUsingAArch32K`); the clause `Inv.hcxEl2` (a rule of Arm's feature
model) gives it. The other queries (`EL2Enabled`, `IsSecureBelowEL3`, ...) are defined in every
configuration: each assertion they make holds once AArch64 is implemented (`Inv.aa64`) and the
exception level queried exists, which their callers check first.

`Ok σ x` says `x` has one behaviour from `σ`: it returns normally, leaving the state alone. The
`ok` tactic proves it of a configuration query from its parts (`dsb_ok`); `noop_matches` then gives
agreement with Kraken's no-op (`dsb_matches`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Dsb

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr

/-- From `σ`, `x` has exactly one behaviour: it returns normally, with a value satisfying `P`,
leaving the state alone. -/
def OkP {α} (σ : St) (P : α → Prop) (x : M α) : Prop := ∃ a, P a ∧ x.run σ = .ok (a, σ)

/-- From `σ`, `x` has exactly one behaviour: it returns normally, leaving the state alone. -/
abbrev Ok {α} (σ : St) (x : M α) : Prop := OkP σ (fun _ => True) x

theorem Ok.run {α} {σ : St} {x : M α} (h : Ok σ x) : ∃ a, x.run σ = .ok (a, σ) :=
  let ⟨a, _, h⟩ := h; ⟨a, h⟩

theorem Ok.bind {α β} {σ : St} {Q : β → Prop} {x : M α} {f : α → M β} (hx : Ok σ x)
    (hf : ∀ a, OkP σ Q (f a)) : OkP σ Q (x >>= f) := by
  obtain ⟨a, -, ha⟩ := hx
  obtain ⟨b, hq, hb⟩ := hf a
  exact ⟨b, hq, by rw [bind_run, ha, Outcome.ok_bind']; exact hb⟩

theorem Ok.bind_eq {α β} {σ : St} {Q : β → Prop} {x : M α} {f : α → M β} {a : α}
    (hx : x.run σ = .ok (a, σ)) (hf : OkP σ Q (f a)) : OkP σ Q (x >>= f) := by
  obtain ⟨b, hq, hb⟩ := hf
  exact ⟨b, hq, by rw [bind_run, hx, Outcome.ok_bind']; exact hb⟩

theorem Ok.bind_get {β} {σ : St} {Q : β → Prop} {f : St → M β} (hf : OkP σ Q (f σ)) :
    OkP σ Q (getThe St >>= f) :=
  Ok.bind_eq rfl hf

theorem Ok.pure {α} {σ : St} {P : α → Prop} (a : α) (h : P a) : OkP σ P (Pure.pure a : M α) :=
  ⟨a, h, rfl⟩

theorem Ok.ite {α} {σ : St} {P : α → Prop} {c : Prop} [Decidable c] {x y : M α}
    (hx : c → OkP σ P x) (hy : ¬c → OkP σ P y) : OkP σ P (if c then x else y) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact hx h
  · rw [ite_eq_right h]; exact hy h

theorem Ok.assert_true {σ : St} (m : String) : Ok σ (Asl.assert true m : M Unit) :=
  ⟨(), trivial, rfl⟩

theorem Ok.slice {σ : St} (x : Bits) (lo n : Int) (h : 0 ≤ lo ∧ 0 ≤ n ∧ lo + n ≤ x.w) :
    Ok σ (Bits.slice x lo n : M Bits) := by
  unfold Bits.slice; rw [ite_eq_left h]; exact Ok.pure _ trivial

theorem ite_bind' {α β} {c : Prop} [Decidable c] (x y : M α) (f : α → M β) :
    ((if c then x else y) >>= f) = if c then x >>= f else y >>= f := by
  split <;> rfl

theorem feat_run (σ : St) (f : Feature) :
    (IsFeatureImplemented f).run σ = .ok (σ.oracle_IsFeatureImplemented f, σ) := rfl

theorem slice_run (σ : St) (x : Bits) (lo n : Int) (h : 0 ≤ lo ∧ 0 ≤ n ∧ lo + n ≤ x.w) :
    (Bits.slice x lo n : M Bits).run σ = .ok (⟨n.toNat, (x.v >>> lo.toNat).setWidth n.toNat⟩, σ) := by
  unfold Bits.slice; rw [ite_eq_left h]; rfl

theorem Ok.feat {σ : St} (f : Feature) : Ok σ (IsFeatureImplemented f) := ⟨_, trivial, rfl⟩

/-- Prove `Ok` of a definition after unfolding it: known results (`x.run σ = .ok (a, σ)`) and
`Ok` of the definitions it calls are hypotheses; impossible branches are closed by evaluating
their conditions. -/
macro "ok" : tactic => `(tactic| repeat' (first
  | assumption
  | (intro h; first
      | (exfalso; simp (config := { decide := true }) only [Bits.eq, Bits.lit, Bool.and_true,
          Bool.true_and, Bool.and_false, Bool.false_and, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, not_true_eq_false, beq_self_eq_true, decide_true,
          Bool.not_eq_true', Bool.not_eq_false] at h; done)
      | simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_true,
          Bool.not_true, Bool.not_false, Bool.false_eq_true] at h
      | skip)
  | (simp only [bind_assoc, pure_bind, ite_bind'])
  | with_reducible apply Ok.bind_get
  | (apply Ok.bind_eq (feat_run _ _))
  | (apply Ok.bind_eq (slice_run _ _ _ _ (by first | decide | (simp; done) | omega)))
  | (with_reducible apply Ok.bind_eq; with_reducible assumption)
  | (with_reducible apply Ok.pure; first | trivial | rfl | (simp; done))
  | with_reducible apply Ok.assert_true
  | with_reducible apply Ok.feat
  | (with_reducible apply Ok.slice; first | decide | (simp; done) | omega)
  | with_reducible apply Ok.ite
  | with_reducible apply Ok.bind
  | with_reducible apply_assumption
  | (exfalso; simp_all (config := { decide := true }) only [Bits.eq, Bits.lit, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.false_or,
      Bool.or_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
      not_true_eq_false, not_false_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      true_and, and_true, false_and, and_false, beq_self_eq_true]; done)))

variable (σ : St)

theorem haveEL2_run : (HaveEL (Bits.lit 2 2)).run σ =
    .ok ((σ.oracle_IsFeatureImplemented .FEAT_AA64EL2 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL2), σ) := by
  unfold HaveEL
  simp (config := { decide := true }) only [ite_false, ite_true,
    IsFeatureImplemented, bind_run, getThe_run, pure_run, Outcome.ok_bind', ite_run]
  cases σ.oracle_IsFeatureImplemented .FEAT_AA64EL2 <;> rfl

theorem haveEL3_run : (HaveEL (Bits.lit 2 3)).run σ =
    .ok ((σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3), σ) := by
  unfold HaveEL
  simp (config := { decide := true }) only [ite_false, ite_true,
    IsFeatureImplemented, bind_run, getThe_run, pure_run, Outcome.ok_bind', ite_run]
  cases σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 <;> rfl

theorem haveA64_run (h : σ.oracle_IsFeatureImplemented .FEAT_AA64EL0 = true) :
    HaveAArch64.run σ = .ok (true, σ) := by
  simp [HaveAArch64, IsFeatureImplemented, h]

theorem haveA64_ok : Ok σ HaveAArch64 := by unfold HaveAArch64; ok

theorem haveA32_3_run : (HaveAArch32EL (Bits.lit 2 3)).run σ =
    .ok (σ.oracle_IsFeatureImplemented .FEAT_AA32EL3, σ) := by
  simp (config := { decide := true }) [HaveAArch32EL, IsFeatureImplemented]

theorem isb3_ok : Ok σ IsSecureBelowEL3 := by
  have h3 := haveEL3_run σ; have h2 := haveEL2_run σ; have := haveA64_ok σ
  unfold IsSecureBelowEL3 SCR SCR_EL3 SecureOnlyImplementation
  ok


theorem haveA32_2_run : (HaveAArch32EL (Bits.lit 2 2)).run σ =
    .ok (σ.oracle_IsFeatureImplemented .FEAT_AA32EL2, σ) := by
  simp (config := { decide := true }) [HaveAArch32EL, IsFeatureImplemented]

theorem haveA32_1_run : (HaveAArch32EL (Bits.lit 2 1)).run σ =
    .ok (σ.oracle_IsFeatureImplemented .FEAT_AA32EL1, σ) := by
  simp (config := { decide := true }) [HaveAArch32EL, IsFeatureImplemented]

theorem soi_ok : Ok σ SecureOnlyImplementation := by
  have := haveEL3_run σ; unfold SecureOnlyImplementation; ok

section
variable (h64 : σ.oracle_IsFeatureImplemented .FEAT_AA64EL0 = true)
include h64

theorem k3_run (lim : Bits → M Bool) (sec : Bool)
    (h3 : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true) :
    (ELStateUsingAArch32K_with lim (Bits.lit 2 3) sec).run σ = .ok ((true, false), σ) := by
  have h3r := haveEL3_run σ; rw [h3] at h3r
  simp only [ELStateUsingAArch32K_with, bind_run, h3r, Outcome.ok_bind', Asl.assert, ite_true,
    pure_run, haveA32_3_run, haveA64_run σ h64, ite_run]
  cases σ.oracle_IsFeatureImplemented .FEAT_AA32EL3 <;> simp (config := { decide := true }) [Bits.eq, Bits.lit]

theorem u3_ok (n : Nat) (h3 : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true) :
    Ok σ (ELUsingAArch32_rec (n + 1) (Bits.lit 2 3)) := by
  obtain ⟨b, hb⟩ := (isb3_ok σ).run
  refine ⟨false, trivial, ?_⟩
  simp only [ELUsingAArch32_rec, ELStateUsingAArch32_with, bind_run, hb, Outcome.ok_bind',
    k3_run σ h64 _ _ h3, Asl.assert, ite_true, pure_run]

section
variable {lim : Bits → M Bool}

omit h64 in
theorem ns_ok (hu : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true → Ok σ (lim (Bits.lit 2 3))) :
    Ok σ (EffectiveSCR_EL3_NS_with lim) := by
  have h3 := haveEL3_run σ
  simp only [EffectiveSCR_EL3_NS_with, HaveSecureState, SCR, SCR_EL3]
  ok

theorem rw_ok (hu : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true → Ok σ (lim (Bits.lit 2 3))) :
    Ok σ (EffectiveSCR_EL3_RW_with lim) := by
  have := ns_ok σ hu; have := haveA64_run σ h64; have := haveA32_1_run σ
  have := haveA32_2_run σ
  simp only [EffectiveSCR_EL3_RW_with, SCR_EL3]
  ok

theorem k2_ok (sec : Bool)
    (hu : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true → Ok σ (lim (Bits.lit 2 3)))
    (h2 : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL2 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL2) = true) :
    OkP σ (fun r => r.1 = true) (ELStateUsingAArch32K_with lim (Bits.lit 2 2) sec) := by
  have h2r := haveEL2_run σ; rw [h2] at h2r
  have := rw_ok σ h64 hu; have := haveA64_run σ h64; have := haveA32_2_run σ
  have := haveEL3_run σ
  simp only [ELStateUsingAArch32K_with, SCR_EL3, HCR_EL2]
  ok

omit h64 in
theorem sel2_ok (hu : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true → Ok σ (lim (Bits.lit 2 3))) :
    Ok σ (IsSecureEL2Enabled_with lim) := by
  have := haveEL3_run σ; have := haveEL2_run σ
  have := soi_ok σ
  simp only [IsSecureEL2Enabled_with, SCR_EL3]
  ok

omit h64 in
theorem el2en_ok (hu : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL3) = true → Ok σ (lim (Bits.lit 2 3))) :
    Ok σ (EL2Enabled_with lim) := by
  have := haveEL3_run σ; have := haveEL2_run σ
  have := sel2_ok σ hu
  simp only [EL2Enabled_with, SCR, SCR_EL3]
  ok

end

theorem u2_ok (n : Nat) (h2 : (σ.oracle_IsFeatureImplemented .FEAT_AA64EL2 ||
      σ.oracle_IsFeatureImplemented .FEAT_AA32EL2) = true) :
    Ok σ (ELUsingAArch32_rec (n + 2) (Bits.lit 2 2)) := by
  obtain ⟨b, hb⟩ := (isb3_ok σ).run
  obtain ⟨⟨k, a⟩, hk, ha⟩ := k2_ok σ h64 b (u3_ok σ h64 n) h2
  simp only at hk; subst hk
  refine ⟨a, trivial, ?_⟩
  rw [ELUsingAArch32_rec]
  simp only [ELStateUsingAArch32_with, bind_run, hb, Outcome.ok_bind', ha,
    Asl.assert, ite_true, pure_run]

theorem hcrx_ok (hhcx : HcxEl2 σ) (haa64 : σ.oracle_IsFeatureImplemented .FEAT_AA64 = true) :
    Ok σ IsHCRXEL2Enabled := by
  have := haveEL3_run σ; have := el2en_ok σ (u3_ok σ h64 2)
  have hu : σ.oracle_IsFeatureImplemented .FEAT_HCX = true →
      Ok σ (ELUsingAArch32 (Bits.lit 2 2)) := fun hx =>
    u2_ok σ h64 1 (by simp [hhcx haa64 hx])
  simp only [IsHCRXEL2Enabled, SCR_EL3, EL2Enabled]
  ok

end

/-! ## The spec's side -/

/-- `DSB` with an option Kraken has: from every state of the environment, it returns normally and
leaves the state alone. -/
theorem dsb_ok (h : Inv σ) (op : BarrierOp) :
    Ok σ (Cls.run .instr_dsb_iclass_memory_barrier ⟨32, barrierWord (barrierField op) 0b100⟩) := by
  have := hcrx_ok σ h.aa64.2.1 h.hcxEl2 h.aa64.1
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_dsb_iclass_memory_barrier
  simp only [Int.reduceSub, Int.reduceAdd, DataSynchronizationBarrier, HCRX_EL2]
  cases op <;> ok

theorem dsb_all (h : Inv σ) (op : BarrierOp) :
    ((Cls.run .instr_dsb_iclass_memory_barrier ⟨32, barrierWord (barrierField op) 0b100⟩).run
      σ).All (fun q => q.2 = σ) (fun _ => False) := by
  obtain ⟨_, -, hr⟩ := dsb_ok σ h op
  rw [hr]; rfl

theorem dsb_match (op : BarrierOp) : (Cls.encodings .instr_dsb_iclass_memory_barrier).any
    (·.matches (barrierWord (barrierField op) 0b100)) = true := by
  cases op <;> decide

/-! ## Kraken's side -/

theorem kraken_dsb [Kraken.Labels] (op : BarrierOp) (s : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .DSB op⟩ s p).All post ↔ post ⟨s, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  exact Iff.rfl

/-! ## Agreement -/

theorem dsb_matches [Kraken.Labels] (op : BarrierOp) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ encode ⟨.W64, .DSB op⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .DSB op⟩ e p ∧ CompleteForAnyPC ⟨.W64, .DSB op⟩ e p := by
  simp only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, List.mem_singleton] at he
  subst he
  exact Barriers.noop_matches _ p _ (kraken_dsb op · p) (dsb_match op)
    (fun _ σ h _ => dsb_all σ h op)

theorem dsb_matchesASL (op : BarrierOp) : MatchesASLAnyPC ⟨.W64, .DSB op⟩ :=
  ⟨fun _ p e he => (dsb_matches op p e he).1, fun _ _ p e he => (dsb_matches op p e he).2⟩

end KrakenASL.Proofs.Dsb
