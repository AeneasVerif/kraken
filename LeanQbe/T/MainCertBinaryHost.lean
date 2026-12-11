/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertScc

/-!
# Binary-Derived `Host` Bridges for `LinkedCert*` (`MainCertBinaryHost`)

Connects `LinkedCert`, `LinkedCertScc`, `LinkedCertTables`, and `LinkedCertSccTables` directly to
any binary-derived `T.mach.Host` whose program equals `cert.code` (or
`cert.code ++ exits.map T.frame.label`) via the shared `HasHostCode` typeclass, avoiding `O(L²)`
`labelsNodupBy` scans over internal `.L` block labels.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-- Typeclass witness bundling a linked certificate's `code`, native `host`, `prog_host`, and
`labelsUnique` proof. -/
class HasHostCode (C : Type 1) (T : outParam Target) (exits : outParam (List Sym)) where
  code : C → List T.Directive
  host : C → T.mach.Host
  prog_host : ∀ c : C, T.mach.prog (host c) = code c ++ exits.map T.frame.label
  labelsUnique : ∀ c : C, T.LabelsUnique (host c)

namespace HasHostCode

theorem labelsUnique_of_prog_exits {C : Type 1} {T : Target} {exits : List Sym}
    [HasHostCode C T exits] (c : C) (h : T.mach.Host)
    (hp : T.mach.prog h = code c ++ exits.map T.frame.label) : T.LabelsUnique h := by
  intro i j l hi hj
  rw [hp, ← prog_host c] at hi hj
  exact labelsUnique c i j l hi hj

theorem labelsUnique_of_prog {C : Type 1} {T : Target} [HasHostCode C T []]
    (c : C) (h : T.mach.Host) (hp : T.mach.prog h = code c) : T.LabelsUnique h :=
  labelsUnique_of_prog_exits c h (by simpa using hp)

theorem code_infix_of_prog_exits {C : Type 1} {T : Target} {exits : List Sym}
    [HasHostCode C T exits] (c : C) (h : T.mach.Host)
    (hp : T.mach.prog h = code c ++ exits.map T.frame.label) :
    (code c).IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]; exact ⟨exits.map T.frame.label, rfl⟩

theorem code_infix_of_prog {C : Type 1} {T : Target} [HasHostCode C T []]
    (c : C) (h : T.mach.Host) (hp : T.mach.prog h = code c) :
    (code c).IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]; exact ⟨[], by simp⟩

end HasHostCode

section Instances
variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
  {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)} {exits : List Sym}
  {nX maxBound : Nat} {extSigs : List SigEntry}

noncomputable instance :
    HasHostCode (LinkedCert T L lt hcl mod ext₀ exits nX maxBound) T exits where
  code c := c.code; host c := c.host; prog_host c := c.prog_host; labelsUnique c := c.labelsUnique

noncomputable instance :
    HasHostCode (LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) T exits where
  code c := c.code; host c := c.host; prog_host c := c.prog_host; labelsUnique c := c.labelsUnique

noncomputable instance :
    HasHostCode (LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound) T exits where
  code c := c.code; host c := c.host; prog_host c := c.prog_host; labelsUnique c := c.labelsUnique

noncomputable instance :
    HasHostCode (LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
      T exits where
  code c := c.code; host c := c.host; prog_host c := c.prog_host; labelsUnique c := c.labelsUnique

end Instances

namespace LinkedCert
variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
  {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

theorem labelsUnique_of_prog_exits (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := HasHostCode.labelsUnique_of_prog_exits cert h hp

theorem labelsUnique_of_prog (cert : LinkedCert T L lt hcl mod ext₀ [] nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) : T.LabelsUnique h :=
  HasHostCode.labelsUnique_of_prog cert h hp

theorem code_infix_of_prog_exits (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog_exits cert h hp

theorem code_infix_of_prog (cert : LinkedCert T L lt hcl mod ext₀ [] nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog cert h hp

end LinkedCert

namespace LinkedCertScc
variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
  {mod : Module} {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
  {extSigs : List SigEntry}

theorem labelsUnique_of_prog_exits
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := HasHostCode.labelsUnique_of_prog_exits cert h hp

theorem labelsUnique_of_prog (cert : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) : T.LabelsUnique h :=
  HasHostCode.labelsUnique_of_prog cert h hp

theorem code_infix_of_prog_exits
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog_exits cert h hp

theorem code_infix_of_prog (cert : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog cert h hp

end LinkedCertScc

namespace LinkedCertTables
variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
  {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)} {exits : List Sym}
  {nX maxBound : Nat}

theorem labelsUnique_of_prog_exits
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := HasHostCode.labelsUnique_of_prog_exits cert h hp

theorem labelsUnique_of_prog (cert : LinkedCertTables T L lt hcl mod tables ext₀ [] nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) : T.LabelsUnique h :=
  HasHostCode.labelsUnique_of_prog cert h hp

theorem code_infix_of_prog_exits
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog_exits cert h hp

theorem code_infix_of_prog (cert : LinkedCertTables T L lt hcl mod tables ext₀ [] nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog cert h hp

end LinkedCertTables

namespace LinkedCertSccTables
variable {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
  {mod : Module} {tables : List CallTable} {ext₀ : List (SigEntry × Nat)} {exits : List Sym}
  {nX maxBound : Nat} {extSigs : List SigEntry}

theorem labelsUnique_of_prog_exits
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := HasHostCode.labelsUnique_of_prog_exits cert h hp

theorem labelsUnique_of_prog
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) : T.LabelsUnique h :=
  HasHostCode.labelsUnique_of_prog cert h hp

theorem code_infix_of_prog_exits
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog_exits cert h hp

theorem code_infix_of_prog
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := HasHostCode.code_infix_of_prog cert h hp

end LinkedCertSccTables

end LeanQbe.T

end