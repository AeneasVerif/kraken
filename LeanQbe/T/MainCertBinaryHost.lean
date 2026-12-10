/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertCore
public import LeanQbe.T.MainCertScc

/-!
# Binary-Derived `Host` Bridges for `LinkedCert` & `LinkedCertScc` (`MainCertBinaryHost`)

Connects a `LinkedCert` or `LinkedCertScc` directly to any binary-derived `T.mach.Host` whose
program equals `cert.code` (or `cert.code ++ exits.map T.frame.label`) via structural label
uniqueness (`compileModule_labelsUnique` / `sccLabelsUnique`) and offset-`0` `IsInfixAt`, avoiding
`O(L²)` `labelsNodupBy` scans over internal `.L` block labels.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LinkedCert

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

/-- Derive `T.LabelsUnique h` for any host `h` whose program equals
`cert.code ++ exits.map T.frame.label`, reusing `compileModule_labelsUnique` without scanning
internal `.L` block labels. -/
theorem labelsUnique_of_prog_exits
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := by
  have hpart := checkLinkList_parts cert.linkCheck
  have hcm : compileModule T.toIsa lt T.frame.raBytes ext₀ exits nX
      (chunksFns cert.chunks) (chunksHints cert.chunks) = .ok (cert.code, cert.bounds) :=
    cert.compiled.compileModule_eq
  intro i j l hi hj
  rw [hp] at hi hj
  exact compileModule_labelsUnique hcl hcm hpart.2.2.2.1
    (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hpart.2.1, hpart.2.2.1⟩)
    i j l hi hj

/-- Derive `T.LabelsUnique h` for any host `h` whose program equals `cert.code` (`exits = []`),
reusing `compileModule_labelsUnique` without scanning internal `.L` block labels. -/
theorem labelsUnique_of_prog
    (cert : LinkedCert T L lt hcl mod ext₀ [] nX maxBound)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code) :
    T.LabelsUnique h :=
  cert.labelsUnique_of_prog_exits h (by simpa using hp)

/-- Prove `cert.code.IsInfixAt (T.mach.prog h) 0` for any host `h` whose program equals
`cert.code ++ exits.map T.frame.label`. -/
theorem code_infix_of_prog_exits
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]
  exact ⟨exits.map T.frame.label, rfl⟩

/-- Prove `cert.code.IsInfixAt (T.mach.prog h) 0` for any host `h` whose program equals
`cert.code` (`exits = []`). -/
theorem code_infix_of_prog
    (cert : LinkedCert T L lt hcl mod ext₀ [] nX maxBound)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]
  exact ⟨[], by simp⟩

end LeanQbe.T.LinkedCert

namespace LeanQbe.T.LinkedCertScc

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
  {extSigs : List SigEntry}

/-- Derive `T.LabelsUnique h` for any host `h` whose program equals
`cert.code ++ exits.map T.frame.label`, reusing `cert.labelsUnique` without scanning internal
`.L` block labels. -/
theorem labelsUnique_of_prog_exits
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := by
  intro i j l hi hj
  rw [hp, ← cert.prog_host] at hi hj
  exact cert.labelsUnique i j l hi hj

/-- Derive `T.LabelsUnique h` for any host `h` whose program equals `cert.code` (`exits = []`),
reusing `cert.labelsUnique` without scanning internal `.L` block labels. -/
theorem labelsUnique_of_prog
    (cert : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code) :
    T.LabelsUnique h :=
  cert.labelsUnique_of_prog_exits h (by simpa using hp)

/-- Prove `cert.code.IsInfixAt (T.mach.prog h) 0` for any host `h` whose program equals
`cert.code ++ exits.map T.frame.label`. -/
theorem code_infix_of_prog_exits
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]
  exact ⟨exits.map T.frame.label, rfl⟩

/-- Prove `cert.code.IsInfixAt (T.mach.prog h) 0` for any host `h` whose program equals
`cert.code` (`exits = []`). -/
theorem code_infix_of_prog
    (cert : LinkedCertScc T L lt hcl mod ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host)
    (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]
  exact ⟨[], by simp⟩

end LeanQbe.T.LinkedCertScc

namespace LeanQbe.T.LinkedCertTables

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}

theorem labelsUnique_of_prog_exits
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := by
  intro i j l hi hj
  rw [hp, ← cert.prog_host] at hi hj
  exact cert.labelsUnique i j l hi hj

theorem labelsUnique_of_prog
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ [] nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    T.LabelsUnique h :=
  cert.labelsUnique_of_prog_exits h (by simpa using hp)

theorem code_infix_of_prog_exits
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ exits nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]; exact ⟨exits.map T.frame.label, rfl⟩

theorem code_infix_of_prog
    (cert : LinkedCertTables T L lt hcl mod tables ext₀ [] nX maxBound)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]; exact ⟨[], by simp⟩

end LeanQbe.T.LinkedCertTables

namespace LeanQbe.T.LinkedCertSccTables

variable {T : Target} {L : TargetLayout T} {lt : LegalTarget}
  {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
  {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
  {extSigs : List SigEntry}

theorem labelsUnique_of_prog_exits
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    T.LabelsUnique h := by
  intro i j l hi hj
  rw [hp, ← cert.prog_host] at hi hj
  exact cert.labelsUnique i j l hi hj

theorem labelsUnique_of_prog
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    T.LabelsUnique h :=
  cert.labelsUnique_of_prog_exits h (by simpa using hp)

theorem code_infix_of_prog_exits
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code ++ exits.map T.frame.label) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]; exact ⟨exits.map T.frame.label, rfl⟩

theorem code_infix_of_prog
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ [] nX maxBound extSigs)
    (h : T.mach.Host) (hp : T.mach.prog h = cert.code) :
    cert.code.IsInfixAt (T.mach.prog h) 0 := by
  rw [hp]; exact ⟨[], by simp⟩

end LeanQbe.T.LinkedCertSccTables

end
