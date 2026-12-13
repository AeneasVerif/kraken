/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Xed.Spec.Ast
public import LeanQbe.T.Examples.Xed.Spec.Lex
public import LeanQbe.T.Examples.Xed.Spec.MetaParser
public import LeanQbe.T.Examples.Xed.Spec.PatTokParser
public import LeanQbe.T.Examples.Xed.Spec.ActionParser
public import LeanQbe.T.Examples.Xed.Spec.PatParser

/-!
# Intel XED ILD Bit-Framing Specification (`IldSpec.lean`)

Declarative instruction-length-decoding (ILD) framing specification over:
- `all-dec-spine.txt` (`ISA()::` prefix/OSZ/ASZ/EVEX splitter chain)
- `all-map-descriptions.txt` (`MapDesc` per-`(space, mapNo)` ModRM/disp/imm hints)
- `all-dec-patterns.txt` (`MODRM()`, `MEMDISP*()`, `BRDISP*()`, `UIMM*()`, `SIMM*()`, `MOD[...]`)

Provides decidable classifiers, structural consistency checkers, and constructive
`<= std3` soundness theorems connecting the raw grammar AST to D1/`X0` ILD tables.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Xed.Spec.IldSpec

open LeanQbe.T.Examples.Xed.Spec
open LeanQbe.T.Examples.Xed.Spec.Lex
open LeanQbe.T.Examples.Xed.Spec.PatParser

-- ============================================================================
-- 1. Declarative ILD Framing Types
-- ============================================================================

/-- ModRM byte requirement for a map cell or nonterminal. -/
public inductive HasModrm where
  | no
  | yes
  | var
  | ignoreMod
  | undef
  deriving Inhabited

public instance : BEq HasModrm := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩

/-- Displacement framing rule implied by map hints or `MEMDISP`/`BRDISP` NTs. -/
public inductive DispRule where
  | none
  | var
  | d8
  | d16
  | d32
  | d64
  | memdispVar
  | brdispZ
  deriving Inhabited

public instance : BEq DispRule := ⟨fun a b => a.ctorIdx == b.ctorIdx⟩

/-- Immediate framing rule implied by map hints or `UIMM`/`SIMM` NTs. -/
public inductive ImmRule where
  | none
  | var
  | constBytes (n : Nat)
  | uimm8
  | uimm8_1
  | uimm16
  | uimm32
  | simm8
  | simmZ
  | uimmV
  deriving Inhabited

private def ImmRule.toKey : ImmRule → Nat × Nat
  | .constBytes n => (2, n)
  | r => (r.ctorIdx, 0)

public def ImmRule.beq (a b : ImmRule) : Bool := a.toKey == b.toKey

public instance : BEq ImmRule := ⟨ImmRule.beq⟩

/-- Static ILD framing summary derived from one `MapDesc`. -/
public structure IldMapRule where
  name : String
  space : MapSpace
  mapNo : MapNo
  hasModrm : HasModrm
  dispRule : DispRule
  immRule : ImmRule
  opcPos : Int
  deriving BEq, Inhabited

/-- High-level ILD nonterminal role classification. -/
public inductive IldNtClass where
  | spine
  | splitter
  | modrm
  | disp (rule : DispRule)
  | imm (rule : ImmRule)
  | other
  deriving BEq, Inhabited

/-- Aggregate D0 ILD specification summary over spine, maps, and decode NTs. -/
public structure IldSummary where
  mapRules : List IldMapRule
  modrmNtCount : Nat
  dispNtCount : Nat
  immNtCount : Nat
  spineValid : Bool
  mapsConsistent : Bool
  deriving BEq, Inhabited

-- ============================================================================
-- 2. Token, Rule & Nonterminal Framing Inspectors
-- ============================================================================

/-- Check whether a pattern token directly mentions ModRM state or calls a ModRM NT. -/
@[expose] public def patTokUsesModrm : PatTok → Bool
  | .capture f _ => f == "MOD" || f == "REG" || f == "RM"
  | .range f _ _ => f == "MOD" || f == "REG" || f == "RM"
  | .guard f _ _ => f == "MOD" || f == "REG" || f == "RM" || f == "MOD3"
  | .captureEq f _ _ _ => f == "MOD" || f == "REG" || f == "RM"
  | .ntCall nm _ =>
    nm == "MODRM" || nm == "MODRM64alt32" || nm == "MODRM32" || nm == "MODRM16" ||
    nm == "VMODRM_XMM" || nm == "VMODRM_YMM" ||
    nm == "UISA_VMODRM_XMM" || nm == "UISA_VMODRM_YMM" || nm == "UISA_VMODRM_ZMM"
  | _ => false

/-- Return bit capture width `some n` when `tok` captures field `fld[b_0..b_{n-1}]`. -/
@[expose] public def patTokCaptureBits (fld : String) : PatTok → Option Nat
  | .capture f bs => if f == fld then some bs.length else none
  | .captureEq f bs _ _ => if f == fld then some bs.length else none
  | _ => none

/-- Extract the LHS list from either rule variant. -/
@[expose] public def ruleLhs : Rule → List PatTok
  | .dec lhs _ => lhs
  | .enc lhs _ => lhs

/-- Extract the RHS action list from either rule variant. -/
@[expose] public def ruleRhs : Rule → List Action
  | .dec _ rhs => rhs
  | .enc _ rhs => rhs

/-- True iff any token in `rule`'s LHS touches ModRM fields or NTs. -/
@[expose] public def ruleUsesModrm (r : Rule) : Bool :=
  (ruleLhs r).any patTokUsesModrm

/-- True iff any rule of `nt` uses ModRM fields or calls a ModRM NT. -/
@[expose] public def ntUsesModrm (nt : NtDef) : Bool :=
  nt.rules.any ruleUsesModrm

/-- Collect all captured bit widths for field `fld` across an NT's rules. -/
@[expose] public def ntCaptureWidths (fld : String) (nt : NtDef) : List Nat :=
  nt.rules.flatMap fun r => (ruleLhs r).filterMap (patTokCaptureBits fld)

/-- Check if an NT calls any NT in `targets`. -/
@[expose] public def ntCallsAny (nt : NtDef) (targets : List String) : Bool :=
  nt.rules.any fun r =>
    (ruleLhs r).any (fun | .ntCall nm _ => targets.contains nm | _ => false) ||
    (ruleRhs r).any (fun
      | .call nm _ | .bindNt _ nm _ => targets.contains nm
      | _ => false)

/-- Classify an NT's displacement role from its name and `DISP[...]` capture widths. -/
@[expose] public def classifyDispNt (nt : NtDef) : Option DispRule :=
  let ws := ntCaptureWidths "DISP" nt
  if ws.isEmpty then none
  else if nt.name == "MEMDISP8" || nt.name == "BRDISP8" then
    if ws.all (· == 8) then some .d8 else none
  else if nt.name == "MEMDISP16" then
    if ws.all (· == 16) then some .d16 else none
  else if nt.name == "MEMDISP32" || nt.name == "BRDISP32" then
    if ws.all (· == 32) then some .d32 else none
  else if nt.name == "BRDISP64" then
    if ws.all (· == 64) then some .d64 else none
  else if nt.name == "BRDISPz" then
    if ws.contains 16 && ws.contains 32 then some .brdispZ else none
  else if nt.name == "MEMDISP" || nt.name == "MEMDISPv" then
    some .memdispVar
  else
    some .var

/-- Classify an NT's immediate role from its name and `UIMM0`/`UIMM1` capture widths. -/
@[expose] public def classifyImmNt (nt : NtDef) : Option ImmRule :=
  let w0 := ntCaptureWidths "UIMM0" nt
  let w1 := ntCaptureWidths "UIMM1" nt
  if w0.isEmpty && w1.isEmpty then none
  else if nt.name == "UIMM8" then
    if w0 == [8] then some .uimm8 else none
  else if nt.name == "UIMM8_1" then
    if w1 == [8] then some .uimm8_1 else none
  else if nt.name == "UIMM16" then
    if w0 == [16] then some .uimm16 else none
  else if nt.name == "UIMM32" then
    if w0 == [32] then some .uimm32 else none
  else if nt.name == "SIMM8" then
    if w0 == [8] then some .simm8 else none
  else if nt.name == "SIMMz" then
    if wsContains16And32 w0 then some .simmZ else none
  else if nt.name == "UIMMv" then
    if wsContains16And32 w0 && w0.contains 64 then some .uimmV else none
  else
    some .var
where
  wsContains16And32 (ws : List Nat) : Bool := ws.contains 16 && ws.contains 32

/-- Classify ModRM behavior of an NT. -/
@[expose] public def classifyModrmNt (nt : NtDef) : HasModrm :=
  if ntUsesModrm nt then .var else .no

/-- Classify any decode NT into its ILD framing role. -/
@[expose] public def classifyIldNt (nt : NtDef) : IldNtClass :=
  if nt.name == "ISA" then .spine
  else if nt.name == "EVEX_SPLITTER" || nt.name == "AVX_SPLITTER" then .splitter
  else if nt.name == "MODRM" || nt.name == "MODRM64alt32" ||
      nt.name == "MODRM32" || nt.name == "MODRM16" ||
      nt.name == "VMODRM_XMM" || nt.name == "VMODRM_YMM" ||
      nt.name == "UISA_VMODRM_XMM" || nt.name == "UISA_VMODRM_YMM" ||
      nt.name == "UISA_VMODRM_ZMM" then .modrm
  else
    match classifyDispNt nt with
    | some dr => .disp dr
    | none =>
      match classifyImmNt nt with
      | some ir => .imm ir
      | none => .other

-- ============================================================================
-- 3. Map Projections & Structural Spine/Map Consistency Validators
-- ============================================================================

/-- Convert a `MapDesc`'s static hints into an `IldMapRule`. -/
@[expose] public def mapToIldRule (m : MapDesc) : IldMapRule :=
  let hm := match m.modrm with
    | .no => HasModrm.no
    | .yes => HasModrm.yes
    | .var => HasModrm.var
  let dr := match m.disp with
    | .no => DispRule.none
    | .var => DispRule.var
  let ir := match m.imm with
    | .var => ImmRule.var
    | .const n => if n == 0 then ImmRule.none else ImmRule.constBytes n
  { name := m.name
  , space := m.space
  , mapNo := m.mapNo
  , hasModrm := hm
  , dispRule := dr
  , immRule := ir
  , opcPos := m.opcPos }

@[expose] public def findNt? (nts : Array NtDef) (nm : String) : Option NtDef :=
  nts.find? (·.name == nm)

@[expose] public def allDistinctKeys {α : Type} [BEq α] (xs : List α) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !rest.contains x && allDistinctKeys rest

/-- Validate `all-dec-spine.txt` structure and linkage against `all-dec-patterns.txt`. -/
@[expose] public def checkSpineValid (spine : NtDef) (decNts : Array NtDef) : Bool :=
  spine.name == "ISA" && !spine.isEnc && !spine.rules.isEmpty &&
  ntCallsAny spine ["PREFIXES"] &&
  ntCallsAny spine ["OSZ_NONTERM"] &&
  ntCallsAny spine ["ASZ_NONTERM"] &&
  (ntCallsAny spine ["EVEX_SPLITTER"] || ntCallsAny spine ["AVX_SPLITTER"]) &&
  (findNt? decNts "PREFIXES").isSome &&
  (findNt? decNts "EVEX_SPLITTER").isSome &&
  match findNt? decNts "MODRM" with
  | some mnt => ntUsesModrm mnt
  | none => false

/-- Validate map descriptions against the declarative ModRM/Disp/Imm NTs. -/
@[expose] public def checkMapIldConsistency (maps : List MapDesc) (decNts : Array NtDef) : Bool :=
  let keys := maps.map fun m => (m.space, m.mapNo)
  let names := maps.map (·.name)
  let hasDisp := ["MEMDISP8", "MEMDISP16", "MEMDISP32", "MEMDISP", "BRDISP8", "BRDISP32"].all
    fun nm => match findNt? decNts nm with
      | some nt => (classifyDispNt nt).isSome
      | none => false
  let hasImm := ["UIMM8", "UIMM8_1", "UIMM16", "UIMM32", "SIMM8", "SIMMz", "UIMMv"].all
    fun nm => match findNt? decNts nm with
      | some nt => (classifyImmNt nt).isSome
      | none => false
  let hasModrm := ["MODRM", "MODRM64alt32", "MODRM32", "MODRM16"].all
    fun nm => match findNt? decNts nm with
      | some nt => ntUsesModrm nt
      | none => false
  !maps.isEmpty && allDistinctKeys keys && allDistinctKeys names &&
    hasDisp && hasImm && hasModrm

/-- Compute the complete D0 ILD framing summary. -/
@[expose] public def ildSummary (spine : NtDef) (maps : List MapDesc) (decNts : Array NtDef) :
    IldSummary :=
  let ntList := decNts.toList
  { mapRules := maps.map mapToIldRule
  , modrmNtCount := (ntList.filter ntUsesModrm).length
  , dispNtCount := (ntList.filter fun nt => (classifyDispNt nt).isSome).length
  , immNtCount := (ntList.filter fun nt => (classifyImmNt nt).isSome).length
  , spineValid := checkSpineValid spine decNts
  , mapsConsistent := checkMapIldConsistency maps decNts }

-- ============================================================================
-- 4. Constructive ILD Framing Soundness Theorems (`<= std3`)
-- ============================================================================

private theorem ntUsesModrm_iff (nt : NtDef) :
    ntUsesModrm nt = true ↔ ∃ r ∈ nt.rules, ∃ t ∈ ruleLhs r, patTokUsesModrm t = true := by
  simp only [ntUsesModrm, ruleUsesModrm, List.any_eq_true]

private theorem mapToIldRule_modrm_eq (m : MapDesc) :
    (m.modrm = .no → (mapToIldRule m).hasModrm = .no) ∧
    (m.modrm = .yes → (mapToIldRule m).hasModrm = .yes) ∧
    (m.modrm = .var → (mapToIldRule m).hasModrm = .var) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> (dsimp only [mapToIldRule]; rw [h])

private theorem mapToIldRule_disp_eq (m : MapDesc) :
    (m.disp = .no → (mapToIldRule m).dispRule = .none) ∧
    (m.disp = .var → (mapToIldRule m).dispRule = .var) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> (dsimp only [mapToIldRule]; rw [h])

private theorem mapToIldRule_imm_zero (m : MapDesc) (h : m.imm = .const 0) :
    (mapToIldRule m).immRule = .none := by
  dsimp only [mapToIldRule]; rw [h]; rfl

public theorem checkSpineValid_sound (spine : NtDef) (decNts : Array NtDef)
    (h : checkSpineValid spine decNts = true) :
    spine.name = "ISA" ∧ spine.isEnc = false ∧ spine.rules ≠ [] ∧
    ntCallsAny spine ["PREFIXES"] = true ∧
    ∃ mnt, findNt? decNts "MODRM" = some mnt ∧ ntUsesModrm mnt = true := by
  unfold checkSpineValid at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hnm, hne_enc⟩, hrules⟩, hpre⟩, _⟩, _⟩, _⟩, _⟩, _⟩, rest⟩ := h
  have hne_l : spine.rules ≠ [] := fun he => by rw [he] at hrules; cases hrules
  refine ⟨beq_iff_eq.mp hnm, hne_enc, hne_l, hpre, ?_⟩
  cases hf : findNt? decNts "MODRM" with
  | none => rw [hf] at rest; cases rest
  | some mnt => rw [hf] at rest; exact ⟨mnt, rfl, rest⟩

public theorem checkMapIldConsistency_nonempty (maps : List MapDesc) (decNts : Array NtDef)
    (h : checkMapIldConsistency maps decNts = true) :
    maps ≠ [] ∧
    ∃ mnt, findNt? decNts "MODRM" = some mnt ∧ ntUsesModrm mnt = true := by
  unfold checkMapIldConsistency at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hne, _⟩, _⟩, _⟩, _⟩, hmod⟩ := h
  have hmaps : maps ≠ [] := fun he => by rw [he] at hne; cases hne
  refine ⟨hmaps, ?_⟩
  simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hmod
  have hmr := hmod "MODRM" (Or.inl rfl)
  cases hf : findNt? decNts "MODRM" with
  | none => rw [hf] at hmr; cases hmr
  | some mnt => rw [hf] at hmr; exact ⟨mnt, rfl, hmr⟩

end LeanQbe.T.Examples.Xed.Spec.IldSpec
