module

public import LeanQbe.T.Amd64.AsmV2.FramingLemmas

/-!
# Verified XED Rule Schema & Chunk-Indexed Lookup Lemmas (`RuleTable`)

Defines the compact `XedFormKey`, `ImmShape`, `OpRole`, and `XedFormDesc` schema extracted
from parsed `XedSpec.XedForm`s, plus the structural `xedSubsetBlocks_getElem_of_chunk` lemma
connecting sharded `xedSubsetRawChunks` (`18` chunks of `<= 18` blocks) to `xedSubsetBlocks`
without triggering kernel `maxRecDepth` on the full `292`-element array.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

public section

/-! ## 1. Schema Types (`ImmShape`, `XedFormKey`, `OpRole`, `XedFormDesc`) -/

inductive ImmShape where
  | none | one | simm8 | uimm8 | simmz | uimmv | brdisp8 | brdisp32
  deriving DecidableEq, Repr, Inhabited

structure XedFormKey where
  iclass : String
  isVex : Bool
  opcodes : List UInt8
  srmBase? : Option UInt8
  modIs3? : Option Bool
  regFixed? : Option Nat
  req66? : Option Bool
  reqF3 : Bool
  reqRexW? : Option Bool
  vexPp : Nat
  immShape : ImmShape
  deriving DecidableEq, Repr, Inhabited

inductive OpRole where
  | mem
  | reg8R | reg8B | reg8SB
  | regvR | regvB | regvSB
  | reg16R | reg16B
  | reg32R | reg32B | reg32N
  | reg64R | reg64B | reg64N
  | regzR | regzB
  | xmmR | xmmB | xmmN
  | ymmR | ymmB | ymmN
  | zmmR | zmmB | zmmN
  | ymmB3 | xmmB3 | mask1
  | orAX | al | cl
  | imm | relbr
  deriving DecidableEq, Repr, Inhabited

structure XedFormDesc where
  key : XedFormKey
  mapNo : Nat
  hasDf64 : Bool
  hasForce64 : Bool
  reqNovsr : Bool
  roles : List OpRole
  deriving DecidableEq, Repr, Inhabited

structure XedRuleEntry where
  desc : XedFormDesc
  chunkIdx : Nat
  blkInChunk : Nat
  formIdx : Nat
  deriving DecidableEq, Repr, Inhabited

@[expose] def eqImmShape (a b : ImmShape) : Bool :=
  a.ctorIdx == b.ctorIdx

theorem eqImmShape_eq_true_iff (a b : ImmShape) : eqImmShape a b = true ↔ a = b := by
  dsimp only [eqImmShape]
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← ImmShape.ofNat_ctorIdx a, ← ImmShape.ofNat_ctorIdx b, h],
    congrArg ImmShape.ctorIdx⟩

@[expose] def eqOpRole (a b : OpRole) : Bool :=
  a.ctorIdx == b.ctorIdx

theorem eqOpRole_eq_true_iff (a b : OpRole) : eqOpRole a b = true ↔ a = b := by
  dsimp only [eqOpRole]
  rw [beq_iff_eq]
  exact ⟨fun h => by rw [← OpRole.ofNat_ctorIdx a, ← OpRole.ofNat_ctorIdx b, h],
    congrArg OpRole.ctorIdx⟩

@[expose] def eqRoleList (xs ys : List OpRole) : Bool :=
  match xs with
  | [] => match ys with | [] => true | _ :: _ => false
  | a :: as => match ys with | [] => false | b :: bs => eqOpRole a b && eqRoleList as bs

theorem eqRoleList_eq_true_iff : ∀ a b : List OpRole, eqRoleList a b = true ↔ a = b
  | [], [] => by dsimp only [eqRoleList]; exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: _, [] => by dsimp only [eqRoleList]; exact ⟨fun h => by (cases h), fun h => by (cases h)⟩
  | [], _ :: _ => by dsimp only [eqRoleList]; exact ⟨fun h => by (cases h), fun h => by (cases h)⟩
  | a :: as, b :: bs => by
    dsimp only [eqRoleList]
    rw [Bool.and_eq_true, eqOpRole_eq_true_iff, eqRoleList_eq_true_iff as bs, List.cons.injEq]

@[expose] def eqFormKey (a b : XedFormKey) : Bool :=
  (a.iclass == b.iclass) && (a.isVex == b.isVex) && (a.opcodes == b.opcodes) &&
  (a.srmBase? == b.srmBase?) && (a.modIs3? == b.modIs3?) && (a.regFixed? == b.regFixed?) &&
  (a.req66? == b.req66?) && (a.reqF3 == b.reqF3) && (a.reqRexW? == b.reqRexW?) &&
  (a.vexPp == b.vexPp) && eqImmShape a.immShape b.immShape

theorem eqFormKey_eq_true_iff (a b : XedFormKey) : eqFormKey a b = true ↔ a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩
  dsimp only [eqFormKey]
  simp only [Bool.and_eq_true, beq_iff_eq, eqImmShape_eq_true_iff, XedFormKey.mk.injEq, and_assoc]

@[expose] def eqFormDesc (a b : XedFormDesc) : Bool :=
  eqFormKey a.key b.key && (a.mapNo == b.mapNo) && (a.hasDf64 == b.hasDf64) &&
  (a.hasForce64 == b.hasForce64) && (a.reqNovsr == b.reqNovsr) && eqRoleList a.roles b.roles

theorem eqFormDesc_eq_true_iff (a b : XedFormDesc) : eqFormDesc a b = true ↔ a = b := by
  rcases a with ⟨ak, a1, a2, a3, a4, a5⟩
  rcases b with ⟨bk, b1, b2, b3, b4, b5⟩
  dsimp only [eqFormDesc]
  simp only [Bool.and_eq_true, beq_iff_eq, eqFormKey_eq_true_iff, eqRoleList_eq_true_iff,
    XedFormDesc.mk.injEq, and_assoc]

/-! ## 2. Structural `XedForm` Checker (`extractFormDesc`) -/

@[expose] def bitsToNatAux (acc : Nat) : List XedBitVal → Option Nat
  | [] => some acc
  | .b0 :: rest => bitsToNatAux (acc * 2) rest
  | .b1 :: rest => bitsToNatAux (acc * 2 + 1) rest
  | .wild :: _ => none

@[expose] def bits8ToByte? (bs : List XedBitVal) : Option UInt8 :=
  if bs.length == 8 then (bitsToNatAux 0 bs).map UInt8.ofNat else none

@[expose] def bits5ToNat? (bs : List XedBitVal) : Option Nat :=
  if bs.length == 5 then bitsToNatAux 0 bs else none

@[expose] def parseRegPat? (bs : List XedBitVal) : Option (Option Nat) :=
  if bs == [.wild, .wild, .wild] then some none
  else if bs.length == 3 then (bitsToNatAux 0 bs).map some
  else none

@[expose] def opSpecToRole? (op : XedOpSpec) : Option OpRole :=
  if op.lhs == "MEM0" || op.lhs == "AGEN" then
    if op.rhs.isEmpty then some .mem else none
  else if op.lhs == "IMM0" then
    if op.rhs.isEmpty then some .imm else none
  else if op.lhs == "RELBR" then
    if op.rhs.isEmpty then some .relbr else none
  else
    match op.rhs with
    | "GPR8_R()" => some .reg8R
    | "GPR8_B()" => some .reg8B
    | "GPR8_SB()" => some .reg8SB
    | "GPRv_R()" => some .regvR
    | "GPRv_B()" => some .regvB
    | "GPRv_SB()" => some .regvSB
    | "GPR16_R()" => some .reg16R
    | "GPR16_B()" => some .reg16B
    | "GPR32_R()" | "VGPR32_R()" => some .reg32R
    | "GPR32_B()" | "VGPR32_B()" => some .reg32B
    | "GPR32_N()" | "VGPR32_N()" => some .reg32N
    | "GPR64_R()" | "VGPR64_R()" => some .reg64R
    | "GPR64_B()" | "VGPR64_B()" => some .reg64B
    | "GPR64_N()" | "VGPR64_N()" => some .reg64N
    | "GPRz_R()" => some .regzR
    | "GPRz_B()" => some .regzB
    | "XMM_R()" => some .xmmR
    | "XMM_B()" => some .xmmB
    | "XMM_N()" => some .xmmN
    | "YMM_R()" => some .ymmR
    | "YMM_B()" => some .ymmB
    | "YMM_N()" => some .ymmN
    | "ZMM_R3()" => some .zmmR
    | "ZMM_B3()" => some .zmmB
    | "ZMM_N3()" => some .zmmN
    | "YMM_B3()" => some .ymmB3
    | "XMM_B3()" => some .xmmB3
    | "MASK1()" => some .mask1
    | "OrAX()" => some .orAX
    | "XED_REG_AL" => some .al
    | "XED_REG_CL" => some .cl
    | _ => none

@[expose] def collectOpRoles : List XedOpSpec → Option (List OpRole)
  | [] => some []
  | op :: rest => do
    let tl ← collectOpRoles rest
    if op.vis == "SUPP" then pure tl
    else
      let r ← opSpecToRole? op
      pure (r :: tl)

structure PatScanState where
  seenVex : Bool := false
  seenEvex : Bool := false
  reqMap? : Option Nat := none
  seenVexPp : Bool := false
  vexPp : Nat := 0
  seenVexVl : Bool := false
  vexVl : Nat := 0
  reqNovsr : Bool := false
  reqNoRexB : Bool := false
  req66? : Option Bool := none
  seenRep0 : Bool := false
  reqNotF3 : Bool := false
  reqF3 : Bool := false
  reqRexW? : Option Bool := none
  opcodes : List UInt8 := []
  srmBase? : Option UInt8 := none
  modIs3? : Option Bool := none
  regFixed? : Option Nat := none
  seenModrmNt : Bool := false
  hasDf64 : Bool := false
  hasForce64 : Bool := false
  seenImmune66 : Bool := false
  seenRefining66 : Bool := false
  evexEsize : Nat := 0
  evexNelem : Nat := 0
  immShape : ImmShape := .none

@[expose] def applyGuardState (st : PatScanState) (fld : String) (op : XedGuardOp) (v : Nat) :
    Option PatScanState :=
  match fld, op, v with
  | "MODE", .eq, 2 => some st
  | "REX2", .eq, 0 => some st
  | "LOCK", .eq, 0 => some st
  | "LZCNT", .eq, 1 => some st
  | "TZCNT", .eq, 1 => some st
  | "REXB4", .eq, 0 => some st
  | "REXB", .eq, 0 => some { st with reqNoRexB := true }
  | "OSZ", .eq, 1 =>
    if st.seenImmune66 || st.seenRefining66 || st.req66? == some false then none
    else some { st with req66? := some true }
  | "OSZ", .eq, 0 =>
    if st.seenImmune66 || st.seenRefining66 || st.req66? == some true then none
    else some { st with req66? := some false }
  | "REP", .eq, 0 =>
    if st.reqF3 then none else some { st with seenRep0 := true }
  | "REP", .neq, 3 =>
    if st.reqF3 then none else some { st with reqNotF3 := true }
  | "REP", .eq, 3 =>
    if st.seenRep0 || st.reqNotF3 then none else some { st with reqF3 := true }
  | "REXW", .eq, 0 =>
    if st.reqRexW? == some true then none else some { st with reqRexW? := some false }
  | "REXW", .eq, 1 =>
    if st.reqRexW? == some false then none else some { st with reqRexW? := some true }
  | "VEXVALID", .eq, 1 => some { st with seenVex := true }
  | "VEXVALID", .eq, 2 => some { st with seenEvex := true }
  | "MAP", .eq, m =>
    match st.reqMap? with
    | some m0 => if m == m0 then some st else none
    | none => some { st with reqMap? := some m }
  | "VEX_PREFIX", .eq, pp =>
    if st.seenVexPp && st.vexPp != pp then none
    else some { st with seenVexPp := true, vexPp := pp }
  | "VL", .eq, vl =>
    if (vl != 0 && vl != 1 && vl != 2) || (st.seenVexVl && st.vexVl != vl) then none
    else some { st with seenVexVl := true, vexVl := vl }
  | "VEXDEST3", .eq, 1 => some { st with reqNovsr := true }
  | "VEXDEST210", .eq, 7 => some { st with reqNovsr := true }
  | "VEXDEST4", .eq, 0 => some { st with seenEvex := true, reqNovsr := true }
  | "UBIT", .eq, 1 => some { st with seenEvex := true }
  | "BCRC", .eq, 0 => some { st with seenEvex := true }
  | "ZEROING", .eq, 0 => some { st with seenEvex := true }
  | _, _, _ => none

@[expose] def ntImmShape? : String → Option ImmShape
  | "ONE" => some .one
  | "SIMM8" => some .simm8
  | "UIMM8" => some .uimm8
  | "SIMMz" => some .simmz
  | "UIMMv" => some .uimmv
  | "BRDISP8" => some .brdisp8
  | "BRDISP32" => some .brdisp32
  | _ => none

@[expose] def scanPatToks (st : PatScanState) : List XedPatTok → Option PatScanState
  | [] => some st
  | .guard fld op v :: rest => do
    let st' ← applyGuardState st fld op v
    scanPatToks st' rest
  | .bits bs :: rest =>
    match bits8ToByte? bs with
    | some b =>
      if st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt then none
      else scanPatToks { st with opcodes := st.opcodes ++ [b] } rest
    | none =>
      match rest with
      | .capture "SRM" [.wild, .wild, .wild] :: rest' =>
        match bits5ToNat? bs with
        | some hi =>
          if st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none then none
          else scanPatToks { st with srmBase? := some (UInt8.ofNat (hi * 8)) } rest'
        | none => none
      | .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest' =>
        match bits5ToNat? bs with
        | some hi =>
          if st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt then
            none
          else scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] } rest'
        | none => none
      | _ => none
  | .capture "MOD" [.b1, .b1] :: .guard "MOD" .eq 3 ::
      .guard "BCRC" .eq 0 :: .guard "UBIT" .eq 1 ::
      .capture "REG" rp :: .capture "RM" [.wild, .wild, .wild] :: rest => do
    if st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none then none
    else
      let rf ← parseRegPat? rp
      scanPatToks { st with seenEvex := true, modIs3? := some true, regFixed? := rf } rest
  | .capture "MOD" [.wild, .wild] :: .guard "MOD" .neq 3 ::
      .guard "UBIT" .eq 1 ::
      .capture "REG" rp :: .capture "RM" [.wild, .wild, .wild] :: rest => do
    if st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none then none
    else
      let rf ← parseRegPat? rp
      scanPatToks { st with seenEvex := true, modIs3? := some false, regFixed? := rf } rest
  | .capture "MOD" [.b1, .b1] :: .guard "MOD" .eq 3 ::
      .capture "REG" rp :: .capture "RM" [.wild, .wild, .wild] :: rest => do
    if st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none then none
    else
      let rf ← parseRegPat? rp
      scanPatToks { st with modIs3? := some true, regFixed? := rf } rest
  | .capture "MOD" [.wild, .wild] :: .guard "MOD" .neq 3 ::
      .capture "REG" rp :: .capture "RM" [.wild, .wild, .wild] :: rest => do
    if st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none then none
    else
      let rf ← parseRegPat? rp
      scanPatToks { st with modIs3? := some false, regFixed? := rf } rest
  | .nt nm :: rest =>
    if nm == "MODRM" then
      if st.modIs3? != some false || st.seenModrmNt || st.immShape != .none then none
      else scanPatToks { st with seenModrmNt := true } rest
    else if nm == "DF64" then
      scanPatToks { st with hasDf64 := true } rest
    else if nm == "FORCE64" then
      scanPatToks { st with hasForce64 := true } rest
    else if nm == "IMMUNE66" then
      scanPatToks { st with seenImmune66 := true } rest
    else if nm == "REFINING66" || nm == "IGNORE66" then
      scanPatToks { st with seenRefining66 := true } rest
    else if nm == "IMMUNE66_LOOP64" then
      if !st.hasDf64 then none else scanPatToks st rest
    else if nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT" then
      scanPatToks st rest
    else if nm == "ESIZE_32_BITS" then
      scanPatToks { st with seenEvex := true, evexEsize := 32 } rest
    else if nm == "ESIZE_64_BITS" then
      scanPatToks { st with seenEvex := true, evexEsize := 64 } rest
    else if nm == "NELEM_FULL" || nm == "NELEM_FULLMEM" then
      let ne := if st.evexEsize == 64 then 8 else 16
      scanPatToks { st with seenEvex := true, evexNelem := ne } rest
    else if nm == "NELEM_ONE" then
      scanPatToks { st with seenEvex := true, evexNelem := 1 } rest
    else if nm == "NELEM_TUPLE4" then
      scanPatToks { st with seenEvex := true, evexNelem := 4 } rest
    else
      match ntImmShape? nm with
      | some ish =>
        if st.immShape != .none then none
        else scanPatToks { st with immShape := ish } rest
      | none => none
  | _ => none

@[expose] def expectedLegacyMap (ops : List UInt8) : Nat :=
  match ops with
  | 0x0F :: 0x38 :: _ => 2
  | 0x0F :: 0x3A :: _ => 3
  | 0x0F :: _ => 1
  | _ => 0

@[expose] def rolesUseYmm (rs : List OpRole) : Bool :=
  rs.any fun
    | .ymmR | .ymmB | .ymmN => true
    | _ => false

@[expose] def rolesUseZmm (rs : List OpRole) : Bool :=
  rs.any fun
    | .zmmR | .zmmB | .zmmN => true
    | _ => false

@[expose] def descSpace (d : XedFormDesc) : XedSpace :=
  if rolesUseZmm d.roles then .evex
  else if d.key.isVex then .vex
  else .legacy

@[expose] def descExpectedDispScale (ic : String) : Nat :=
  if ic == "VBROADCASTSD" then 8
  else if ic == "VINSERTF64X4" || ic == "VEXTRACTF64X4" then 32
  else 64

@[expose] def rolesHasVec (rs : List OpRole) : Bool :=
  rs.any fun
    | .xmmR | .xmmB | .xmmN | .ymmR | .ymmB | .ymmN
    | .zmmR | .zmmB | .zmmN | .ymmB3 | .xmmB3 => true
    | _ => false

@[expose] def isRefining66Iclass (ic : String) : Bool :=
  ic == "MOVDQU" || ic == "MOVDQA" || ic == "PADDD" || ic == "PSHUFB" ||
  ic == "PSHUFD" || ic == "PALIGNR" || ic == "PBLENDW"

@[expose] def isClr66Iclass (ic : String) : Bool :=
  ic == "ADCX" || ic == "ADOX" || isRefining66Iclass ic

@[expose] def isVexLigIclass (ic : String) : Bool :=
  ic == "VADDSD" || ic == "VSUBSD" || ic == "VMULSD" || ic == "VDIVSD" ||
  ic == "VSQRTSD" || ic == "VFMADD231SD" || ic == "VUCOMISD" ||
  ic == "VCVTSI2SD" || ic == "VCVTTSD2SI"

@[expose] def extractFormDesc (form : XedForm) : Option XedFormDesc := do
  let st ← scanPatToks {} form.pattern
  let roles ← collectOpRoles form.operands
  let okMod := (st.modIs3? == some false) == st.seenModrmNt
  let okSpace :=
    form.space == (if st.seenEvex then .evex else if st.seenVex then .vex else .legacy) &&
    (st.seenEvex == rolesUseZmm roles) && !(st.seenEvex && st.seenVex)
  let okMap :=
    if st.seenVex || st.seenEvex then
      form.mapNo == st.reqMap?.getD 1 && st.req66?.isNone && !st.reqF3
    else
      form.mapNo == expectedLegacyMap st.opcodes && st.reqMap?.all (· == form.mapNo)
  let okVl :=
    if st.seenEvex then
      st.seenVexVl && st.vexVl == 2
    else if st.seenVex then
      if isVexLigIclass form.iclass then
        !st.seenVexVl && !rolesUseYmm roles
      else
        st.seenVexVl && st.vexVl == (if rolesUseYmm roles then 1 else 0)
    else
      !st.seenVexVl
  let okScale :=
    if st.seenEvex && st.modIs3? == some false then
      (st.evexEsize * st.evexNelem) / 8 == descExpectedDispScale form.iclass
    else
      st.evexEsize == 0 && st.evexNelem == 0
  if !okMod || !okSpace || !okMap || !okVl || !okScale then none
  else if st.reqNoRexB !=
      (!st.seenVex && !st.seenEvex && roles.isEmpty && st.opcodes == [0x90] &&
        form.iclass == "NOP") then none
  else if st.seenImmune66 != (form.iclass == "ADCX" || form.iclass == "ADOX") then none
  else if st.seenImmune66 &&
      (st.hasDf64 || st.hasForce64 || st.immShape != .none ||
       st.opcodes != [0x0F, 0x38, 0xF6]) then none
  else if st.seenRefining66 != (rolesHasVec roles && isRefining66Iclass form.iclass) then none
  else if st.seenRefining66 &&
      (st.seenVex || st.seenEvex || st.hasDf64 || st.hasForce64 ||
       st.immShape == .simmz || st.immShape == .uimmv) then none
  else
    pure
      { key :=
          { iclass := form.iclass
          , isVex := st.seenVex
          , opcodes := st.opcodes
          , srmBase? := st.srmBase?
          , modIs3? := st.modIs3?
          , regFixed? := st.regFixed?
          , req66? := st.req66?
          , reqF3 := st.reqF3
          , reqRexW? := st.reqRexW?
          , vexPp := st.vexPp
          , immShape := st.immShape }
      , mapNo := form.mapNo
      , hasDf64 := st.hasDf64
      , hasForce64 := st.hasForce64
      , reqNovsr := st.reqNovsr
      , roles }

/-! ## 3. Chunk Offset Indexing & Kernel Entry Verification -/

@[expose] def rawBlockNoNewline (lines : List String) : Bool :=
  lines.all (fun l => !(l.toByteArray.data.toList.any (· == 10)))

@[expose] def descExpectedMemWidth (d : XedFormDesc) : String :=
  if d.key.iclass == "LEA" then ""
  else if d.key.iclass == "MOVUPS" then "ps"
  else if d.key.iclass ∈ ["ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX"] then
    if d.key.reqRexW? == some true then "q" else "d"
  else if d.key.iclass == "MOVSXD" then
    if d.key.reqRexW? == some true then "d" else "z"
  else if d.key.iclass == "MOVSX" || d.key.iclass == "MOVZX" then
    match d.key.opcodes with
    | [0x0F, 0xBE] | [0x0F, 0xB6] => "b"
    | _ => "w"
  else if rolesUseZmm d.roles then
    if d.key.iclass ∈ ["VMOVDQU32", "VMOVUPD"] then "zd"
    else if d.key.iclass == "VBROADCASTSD" then "q"
    else if d.key.iclass ∈ ["VINSERTF64X4", "VEXTRACTF64X4"] then "qq"
    else "vv"
  else if rolesHasVec d.roles || (d.key.isVex && d.key.iclass == "VCVTTSD2SI") then
    if d.key.iclass ∈ ["MOVAPS", "ADDPS", "SUBPS"] then "ps"
    else if d.key.iclass == "VMOVD" then "d"
    else if d.key.iclass == "VCVTSI2SD" then
      if d.key.reqRexW? == some true then "q" else "d"
    else if d.key.iclass ∈ ["VMOVQ", "VADDSD", "VSUBSD", "VMULSD", "VDIVSD",
        "VSQRTSD", "VFMADD231SD", "VUCOMISD", "VCVTTSD2SI", "VBROADCASTSD"] then "q"
    else if d.key.iclass == "VCVTPS2PD" then
      if rolesUseYmm d.roles then "dq" else "q"
    else if d.key.iclass ∈ ["VINSERTF128", "VEXTRACTF128"] then "dq"
    else if rolesUseYmm d.roles then "qq"
    else "dq"
  else
    match d.key.opcodes with
    | [0x0F, b] =>
      if b == 0x18 && d.key.regFixed?.isSome then "mprefetch"
      else if 0x90 ≤ b.toNat && b.toNat ≤ 0x9F then "b"
      else "v"
    | [0x80] | [0xF6] | [0xFE] | [0xD0] | [0xD2] | [0xC0] | [0xC6]
    | [0x88] | [0x8A] | [0x84] => "b"
    | [b] =>
      if b.toNat < 0x40 && (b.toNat % 8 == 0 || b.toNat % 8 == 2) then "b" else "v"
    | _ => "v"

@[expose] def formMemWidthsOk (form : XedForm) (d : XedFormDesc) : Bool :=
  form.operands.all fun op =>
    if op.vis != "SUPP" && (op.lhs == "MEM0" || op.lhs == "AGEN") then
      op.width == descExpectedMemWidth d
    else true

@[expose] def checkEntryAgainstChunk (chunk : List (String × List String))
    (e : XedRuleEntry) : Bool :=
  match chunk[e.blkInChunk]? with
  | none => false
  | some (_, lines) =>
    match lines with
    | [] => false
    | a :: rest =>
      rawBlockNoNewline (a :: rest) &&
      match parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) with
      | .error _ => false
      | .ok forms =>
        match forms[e.formIdx]? with
        | none => false
        | some form =>
          match extractFormDesc form with
          | none => false
          | some d => eqFormDesc d e.desc && formMemWidthsOk form e.desc

@[expose] def chunkPrefixSum (cs : List (List (String × List String))) (idx : Nat) : Nat :=
  match cs with
  | [] => 0
  | c :: rest =>
    match idx with
    | 0 => 0
    | k + 1 => c.length + chunkPrefixSum rest k

@[expose] def entryBlkIdx (e : XedRuleEntry) : Nat :=
  chunkPrefixSum xedSubsetRawChunks e.chunkIdx + e.blkInChunk

end

private theorem getElem?_flatten_chunks :
    ∀ (cs : List (List (String × List String))) (ci bi : Nat)
      (hlt : ci < cs.length) (hbi : bi < (cs[ci]'hlt).length),
      (cs.flatten.map fun p => (p.1, xedJoinLines p.2))[chunkPrefixSum cs ci + bi]? =
        some ((cs[ci]'hlt)[bi].1, xedJoinLines ((cs[ci]'hlt)[bi].2))
  | [], ci, _, hlt, _ => by cases hlt
  | c :: rest, 0, bi, _, hbi => by
    have hbi' : bi < c.length := hbi
    dsimp only [chunkPrefixSum]
    simp only [Nat.zero_add, List.flatten_cons, List.map_append]
    rw [List.getElem?_append_left (by simp [hbi']), List.getElem?_map,
      List.getElem?_eq_getElem hbi']
    rfl
  | c :: rest, ci + 1, bi, hlt, hbi => by
    dsimp only [chunkPrefixSum]
    simp only [List.flatten_cons, List.map_append]
    have hlt' : ci < rest.length := Nat.lt_of_succ_lt_succ hlt
    have hle : (c.map fun p => (p.1, xedJoinLines p.2)).length ≤
        c.length + (chunkPrefixSum rest ci + bi) := by
      simp only [List.length_map]; omega
    rw [Nat.add_assoc, List.getElem?_append_right hle]
    have hsub : c.length + (chunkPrefixSum rest ci + bi) -
        (c.map fun p => (p.1, xedJoinLines p.2)).length = chunkPrefixSum rest ci + bi := by
      simp only [List.length_map]; omega
    rw [hsub]
    exact getElem?_flatten_chunks rest ci bi hlt' hbi

public section

theorem checkEntryAgainstChunk_sound {ci : Nat} (hci : ci < xedSubsetRawChunks.length)
    {e : XedRuleEntry} (hchunk : e.chunkIdx = ci)
    (hok : checkEntryAgainstChunk (xedSubsetRawChunks[ci]'hci) e = true) :
    ∃ (hlt : entryBlkIdx e < xedSubsetBlocks.size) (forms : List XedForm) (form : XedForm),
      parseXedBlock (xedSubsetBlocks[entryBlkIdx e]'hlt).2 = .ok forms ∧
      form ∈ forms ∧
      extractFormDesc form = some e.desc ∧
      formMemWidthsOk form e.desc = true := by
  dsimp only [checkEntryAgainstChunk] at hok
  cases hblk : (xedSubsetRawChunks[ci]'hci)[e.blkInChunk]? with
  | none => rw [hblk] at hok; cases hok
  | some p =>
    rw [hblk] at hok
    rcases p with ⟨ic, lines⟩
    cases lines with
    | nil => cases hok
    | cons a rest =>
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      have hno : rawBlockNoNewline (a :: rest) = true := hok.1
      have hparse := hok.2
      cases hp : parseXedLinesAux "" "" none none []
          ((a :: rest).map (·.toByteArray.data.toList)) with
      | error _ => rw [hp] at hparse; cases hparse
      | ok forms =>
        rw [hp] at hparse; dsimp only at hparse
        cases hf : forms[e.formIdx]? with
        | none => rw [hf] at hparse; cases hparse
        | some form =>
          rw [hf] at hparse; dsimp only at hparse
          cases hd : extractFormDesc form with
          | none => rw [hd] at hparse; cases hparse
          | some desc =>
            rw [hd] at hparse; dsimp only at hparse
            simp only [Bool.and_eq_true] at hparse
            have hdescEq : desc = e.desc := (eqFormDesc_eq_true_iff desc e.desc).mp hparse.1
            have hmw : formMemWidthsOk form e.desc = true := hparse.2
            have hdesc : extractFormDesc form = some e.desc := by rw [hd, hdescEq]
            have hbi : e.blkInChunk < (xedSubsetRawChunks[ci]'hci).length :=
              (List.getElem?_eq_some_iff.mp hblk).1
            have heq : (xedSubsetRawChunks[ci]'hci)[e.blkInChunk] = (ic, a :: rest) :=
              (List.getElem?_eq_some_iff.mp hblk).2
            have hflat := getElem?_flatten_chunks xedSubsetRawChunks ci e.blkInChunk hci hbi
            rw [heq] at hflat
            have hidxEq : entryBlkIdx e = chunkPrefixSum xedSubsetRawChunks ci + e.blkInChunk := by
              dsimp only [entryBlkIdx]; rw [hchunk]
            have hltFlat := (List.getElem?_eq_some_iff.mp hflat).1
            have hlt : entryBlkIdx e < xedSubsetBlocks.size := by
              show entryBlkIdx e <
                (xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2)).length
              rw [hidxEq]
              exact hltFlat
            have hblkVal : (xedSubsetBlocks[entryBlkIdx e]'hlt).2 = xedJoinLines (a :: rest) := by
              have h2 := (List.getElem?_eq_some_iff.mp hflat).2
              have hidxEq' : (xedSubsetBlocks[entryBlkIdx e]'hlt) =
                  ((xedSubsetRawChunks.flatten.map fun p => (p.1, xedJoinLines p.2))[
                    chunkPrefixSum xedSubsetRawChunks ci + e.blkInChunk]'hltFlat) := by
                have hk : ∀ {α : Type} {xs : List α} {i j : Nat} (hi : i < xs.toArray.size)
                    (hj : j < xs.length), i = j → xs.toArray[i]'hi = xs[j]'hj := by
                  intro α xs i j hi hj he; subst he; rfl
                exact hk hlt hltFlat hidxEq
              rw [hidxEq', h2]
            have hp2 : parseXedBlock (xedSubsetBlocks[entryBlkIdx e]'hlt).2 = .ok forms := by
              dsimp only [rawBlockNoNewline] at hno
              have hjn := parseXedBlock_xedJoinLines a rest hno
              rw [hblkVal, hjn]
              exact hp
            exact ⟨hlt, forms, form, hp2, List.mem_of_getElem? hf, hdesc, hmw⟩

end

end LeanQbe.T.Amd64.AsmV2
