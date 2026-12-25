module

public import KrakenASL.Proofs.Mem
public import KrakenASL.Statement

/-! # Register families (`ASL_FINDINGS.md`, finding 3)

Arm's release reads some registers through a register-family type (`SCTLRType`, ...) that it does
not declare; `translate/asl/interface.asl` gives each family the layout of one member register.
`translate/famcheck.py` lists every field the spec slice reads or writes through a family value and
compares its position in every member register's own type (pinned in
`translate/famcheck-expected.txt`). In this release only `SCTLRType` is in the slice, and two of
its fields, `E0E` and `SA0`, are not fields of `SCTLR_EL3`. Both are read only through `SCTLR_ELx`,
which selects the register of the current stage 1 translation regime. Under `Inv` that regime is
EL1 or EL2, so `SCTLR_ELx` reads `SCTLR_EL1` or `SCTLR_EL2`, which have both fields at the
interface's positions, and never `SCTLR_EL3`. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

/-- A computation that returns `a` or `b` according to a Boolean it computes returns `a` or `b`. -/
theorem bind_ite_ok {ε α β} {x : Outcome ε (Bool × α)} {a b r : β} {s' : α}
    (h : (x >>= fun p => if p.1 = true then Outcome.ok (a, p.2) else Outcome.ok (b, p.2)) =
      .ok (r, s')) : r = a ∨ r = b := by
  cases x with
  | ok p =>
    obtain ⟨c, s⟩ := p
    cases c <;> simp at h <;> simp [h.1]
  | exc => cases h
  | fail => cases h
  | chooseBits => cases h
  | chooseInt => cases h

/-- Under `Inv`, EL0's stage 1 translation regime is EL1 or EL2, never EL3. -/
theorem s1TranslationRegime_inv {σ σ' : St} {r : Bits} (h : Inv σ)
    (hr : «S1TranslationRegime-1».run σ = .ok (r, σ')) :
    r = Bits.lit 2 1 ∨ r = Bits.lit 2 2 := by
  have hel := h.el0
  have hv : σ.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  obtain ⟨-, h0, -⟩ := h.aa64
  rcases h64 : σ.oracle_IsFeatureImplemented .FEAT_AA64EL3 <;>
    rcases h32 : σ.oracle_IsFeatureImplemented .FEAT_AA32EL3 <;>
    rcases hvhe : σ.oracle_IsFeatureImplemented .FEAT_VHE <;>
    simp [«S1TranslationRegime-1», S1TranslationRegime, ELUsingAArch32, ELUsingAArch32_rec,
      ELStateUsingAArch32_with, ELStateUsingAArch32K_with, IsSecureBelowEL3, HaveEL, HaveAArch32EL,
      HaveAArch64, IsFeatureImplemented, SecureOnlyImplementation, SCR, SCR_EL3,
      Asl.assert, Asl.Bits.eq, Asl.Bits.lit, hel, hv, h0, h64, h32, hvhe] at hr
  all_goals first
    | (obtain ⟨rfl, -⟩ := hr; first | (left; rfl) | (right; rfl))
    | (rcases bind_ite_ok hr with rfl | rfl <;> first | (left; rfl) | (right; rfl))

/-- Under `Inv`, `SCTLR_ELx` reads `SCTLR_EL1` or `SCTLR_EL2`, never `SCTLR_EL3`: so every field
read through it is at the position `interface.asl` gives `SCTLRType` (`SCTLR_EL1`'s), including
`E0E` and `SA0`, which `SCTLR_EL3` does not have. -/
theorem sctlr_elx_inv {σ σ' : St} {v : Bits} (h : Inv σ) (hv : SCTLR_ELx.run σ = .ok (v, σ')) :
    v = ⟨64, σ._SCTLR_EL1⟩ ∨ v = ⟨64, σ._SCTLR_EL2⟩ := by
  have : Pres «S1TranslationRegime-1» := by
    have := pres_s1tr; unfold «S1TranslationRegime-1»; pres
  unfold SCTLR_ELx at hv
  simp only [bind_run] at hv
  obtain ⟨⟨r, σ1⟩, h1, h2⟩ := Outcome.ok_of_bind_ok hv
  obtain rfl := this.eq_of_ok h1
  rcases s1TranslationRegime_inv h h1 with rfl | rfl <;>
    simp [SCTLR_EL, SCTLR_EL1, SCTLR_EL2, Asl.Bits.eq, Asl.Bits.lit] at h2 <;> simp [← h2.1]

end KrakenASL.Proofs
