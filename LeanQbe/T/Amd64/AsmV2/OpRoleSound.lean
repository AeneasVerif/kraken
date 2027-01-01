module

public import LeanQbe.T.Amd64.AsmV2.DecodeSound
public import LeanQbe.T.Amd64.AsmV2.RuleTableData

/-!
# Operand Role Extraction, Packet-to-XED Lookup & Resolution Soundness (`OpRoleSound`, `<= std3`)

Zero `bv_decide`, zero `native_decide`, zero `sorry`. Connects:
1. `RuleTableData` (`hasFormSpec`) + `DecodeSound.matchPatToks_of_scanPatToks` →
   `encodePacket_decodes_of_desc`.
2. `collectOpRoles` & `evalFormOperands` → `RoleOpMatches` / `List.Forall₂` extraction (`0..3`).
3. `Codec` resolution (`resolveReg64`, `resolveDisp`, `resolveMemAddr`, `resolveRm`,
   `resolveImmVal`, `fitsImm8`, `resolveImm8Const`) → `XedMatchesKraken` (`xedRegMatches`,
   `xedRmMatches`, `xedImmMatches`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2

open Kraken.X64


/-! ## 1. `hasFormSpec` & `encodePacket_decodes_of_desc` -/

@[expose] public def hasFormSpec (d : XedFormDesc) : Bool :=
  allRuleEntries.any (fun e => eqFormDesc e.desc d)

public theorem hasFormSpec_sound {d : XedFormDesc} (h : hasFormSpec d = true) :
    ∃ e ∈ allRuleEntries, e.desc = d := by
  unfold hasFormSpec at h
  obtain ⟨e, hm, heq⟩ := List.any_eq_true.mp h
  exact ⟨e, hm, (eqFormDesc_eq_true_iff e.desc d).mp heq⟩

public theorem validPacket_len_pos {p : EncPacket} (hval : validPacket p = true) :
    1 ≤ (encodePacket p).length := by
  unfold validPacket at hval
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hval).2).1

public theorem validPacket_len_le_15 {p : EncPacket} (hval : validPacket p = true) :
    (encodePacket p).length ≤ 15 := by
  unfold validPacket at hval
  exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp hval).2).2

private theorem encodeMemAddr_length_le_6 (reg3 : BitVec 3) (a : MemAddr) :
    (encodeMemAddr reg3 a).length ≤ 6 := by
  cases a with
  | baseDisp b disp =>
    dsimp only [encodeMemAddr]
    cases (b == .rsp || b == .r12) <;> cases disp <;>
      simp only [dispBytes, u32LE, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_cons, List.length_nil] <;>
      decide
  | sib _ _ _ disp =>
    dsimp only [encodeMemAddr]
    cases disp <;>
      simp only [dispBytes, u32LE, List.length_append, List.length_cons, List.length_nil] <;>
      decide
  | idxOnly _ _ _ =>
    dsimp only [encodeMemAddr]
    simp only [u32LE, List.length_append, List.length_cons, List.length_nil]
    decide
  | ripRel _ =>
    dsimp only [encodeMemAddr]
    simp only [u32LE, List.length_append, List.length_cons, List.length_nil]
    decide

public theorem encodeRm_length_le_6 (reg3 : BitVec 3) :
    (rm : Rm) → (encodeRm reg3 rm).length ≤ 6
  | .reg _ => by
    dsimp only [encodeRm]
    simp only [List.length_cons, List.length_nil]
    decide
  | .mem a => encodeMemAddr_length_le_6 reg3 a

public theorem encodeImm_length_le_4 {imm : Imm} (hnot64 : ∀ v, imm ≠ .u64 v) :
    (encodeImm imm).length ≤ 4 := by
  cases imm with
  | none => exact Nat.zero_le 4
  | u8 _ => exact Nat.succ_le_succ (Nat.zero_le 3)
  | u16 _ =>
    dsimp only [encodeImm]
    simp only [u16LE, List.length_cons, List.length_nil]
    decide
  | u32 _ =>
    dsimp only [encodeImm]
    simp only [u32LE, List.length_cons, List.length_nil]
    decide
  | u64 v => exact absurd rfl (hnot64 v)

public theorem encodeSpine_legacy_length_le_2 {h66 hF3 : Bool}
    {rex? : Option (Bool × Bool × Bool × Bool)} (hnotBoth : !(h66 && hF3) = true) :
    (encodeSpine (.legacy h66 hF3 rex?)).length ≤ 2 := by
  cases h66 <;> cases hF3 <;> cases rex? <;>
    first | exact absurd hnotBoth (by decide) | simp [encodeSpine]

private theorem stepLegacyPrefix_get_meta {env env' : FieldEnv} {b : UInt8}
    (h : stepLegacyPrefix env b = some env')
    (h0 : env.get "ELEMENT_SIZE" = 0 ∧ env.get "NELEM" = 0) :
    env'.get "ELEMENT_SIZE" = 0 ∧ env'.get "NELEM" = 0 := by
  have hreset : (resetRex env).get "ELEMENT_SIZE" = 0 ∧ (resetRex env).get "NELEM" = 0 := by
    unfold resetRex; split
    · exact h0
    · simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]; exact h0
  unfold stepLegacyPrefix at h; dsimp only at h
  split at h
  all_goals first
    | (cases h; exact hreset)
    | (cases h; simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
       exact hreset)
    | (split at h
       · cases h; simp only [FieldEnv.get_set_iff, beq_iff_eq, String.reduceEq, ↓reduceIte]
         exact h0
       · cases h)

private theorem scanLegacyPrefixes_get_meta (bytes : ByteArray) (off : Nat) (env : FieldEnv) :
    ∀ fuel, (env.get "ELEMENT_SIZE" = 0 ∧ env.get "NELEM" = 0) →
      (scanLegacyPrefixes bytes off env fuel).1.get "ELEMENT_SIZE" = 0 ∧
      (scanLegacyPrefixes bytes off env fuel).1.get "NELEM" = 0
  | 0, h0 => h0
  | fuel + 1, h0 => by
    unfold scanLegacyPrefixes
    cases readByteAt? bytes off with
    | none => exact h0
    | some b =>
      dsimp only
      cases hs : stepLegacyPrefix env b with
      | none => exact h0
      | some env' =>
        dsimp only
        exact scanLegacyPrefixes_get_meta bytes (off + 1) env' fuel
          (stepLegacyPrefix_get_meta hs h0)

private theorem set_get_meta {env : FieldEnv} {k : String} {v : Nat}
    (h0 : env.get "ELEMENT_SIZE" = 0 ∧ env.get "NELEM" = 0)
    (h1 : k ≠ "ELEMENT_SIZE" := by decide) (h2 : k ≠ "NELEM" := by decide) :
    (env.set k v).get "ELEMENT_SIZE" = 0 ∧ (env.set k v).get "NELEM" = 0 :=
  ⟨by rw [FieldEnv.get_set_ne _ h1.symm]; exact h0.1,
   by rw [FieldEnv.get_set_ne _ h2.symm]; exact h0.2⟩

private theorem setLong64Sizes_get_meta (env : FieldEnv)
    (h0 : env.get "ELEMENT_SIZE" = 0 ∧ env.get "NELEM" = 0) :
    (setLong64Sizes env).get "ELEMENT_SIZE" = 0 ∧ (setLong64Sizes env).get "NELEM" = 0 := by
  unfold setLong64Sizes; exact set_get_meta (set_get_meta (set_get_meta h0))

private theorem decodeVex3_get_meta (env : FieldEnv) (p1 p2 : UInt8)
    (h0 : env.get "ELEMENT_SIZE" = 0 ∧ env.get "NELEM" = 0) :
    (decodeVex3 env p1 p2).get "ELEMENT_SIZE" = 0 ∧ (decodeVex3 env p1 p2).get "NELEM" = 0 := by
  unfold decodeVex3; apply setLong64Sizes_get_meta
  exact set_get_meta (set_get_meta (set_get_meta (set_get_meta (set_get_meta
    (set_get_meta (set_get_meta (set_get_meta (set_get_meta (set_get_meta h0)))))))))

private theorem decodeEvex_get_meta (env : FieldEnv) (p0 p1 p2 : UInt8)
    (h0 : env.get "ELEMENT_SIZE" = 0 ∧ env.get "NELEM" = 0) :
    (decodeEvex env p0 p1 p2).get "ELEMENT_SIZE" = 0 ∧
    (decodeEvex env p0 p1 p2).get "NELEM" = 0 := by
  unfold decodeEvex; apply setLong64Sizes_get_meta
  exact set_get_meta (set_get_meta (set_get_meta (set_get_meta (set_get_meta
    (set_get_meta (set_get_meta (set_get_meta (set_get_meta (set_get_meta
    (set_get_meta (set_get_meta (set_get_meta (set_get_meta (set_get_meta
    (set_get_meta h0)))))))))))))))

private theorem evalSpinePrefix_get_meta {bytes : ByteArray} {sp : XedSpace} {mp off : Nat}
    {env₁ : FieldEnv} (h : evalSpinePrefix bytes = some (sp, mp, env₁, off)) :
    env₁.get "ELEMENT_SIZE" = 0 ∧ env₁.get "NELEM" = 0 := by
  unfold evalSpinePrefix at h; dsimp only at h
  have hscan := scanLegacyPrefixes_get_meta bytes 0
    (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14 ⟨rfl, rfl⟩
  generalize scanLegacyPrefixes bytes 0
    (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14 = sr at h hscan
  rcases sr with ⟨envP, off1⟩; dsimp only at h hscan
  cases hr0 : readByteAt? bytes off1 with
  | none => rw [hr0] at h; cases h
  | some b =>
    rw [hr0] at h; dsimp only at h
    split at h
    · cases hr1 : readByteAt? bytes (off1 + 1) <;> cases hr2 : readByteAt? bytes (off1 + 2) <;>
        rw [hr1, hr2] at h <;> try (cases h; done)
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, _, rfl, _⟩; exact decodeVex3_get_meta _ _ _ hscan
    · split at h
      · cases hr1 : readByteAt? bytes (off1 + 1) <;> rw [hr1] at h <;> try (cases h; done)
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl, _⟩; exact decodeVex3_get_meta _ _ _ hscan
      · split at h
        · cases hr1 : readByteAt? bytes (off1 + 1) <;> cases hr2 : readByteAt? bytes (off1 + 2) <;>
            cases hr3 : readByteAt? bytes (off1 + 3) <;> rw [hr1, hr2, hr3] at h <;>
            try (cases h; done)
          dsimp only at h; split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, _, rfl, _⟩; exact decodeEvex_get_meta _ _ _ _ hscan
          · cases h
        · cases hm : peekLegacyMap bytes off1 <;> rw [hm] at h <;> try (cases h; done)
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl, _⟩; apply setLong64Sizes_get_meta
          exact set_get_meta (set_get_meta hscan)

public theorem encodePacket_decodes_of_desc_w {p : EncPacket} {d : XedFormDesc}
    {isOne isRel : Bool} (tail : List UInt8 := [])
    (hhas : hasFormSpec d = true)
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false) :
    ∃ (form : XedForm) (env₂ : FieldEnv),
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
        { len := (encodePacket p).length
        , iclass := d.key.iclass
        , iform := form.iform
        , env := env₂
        , ops := evalFormOperands form env₂ } ∧
      FinalEnvAt p d isOne isRel env₂ ∧
      collectOpRoles form.operands = some d.roles ∧
      formMemWidthsOk form d = true := by
  have hlen15 : (encodePacket p).length ≤ 15 := validPacket_len_le_15 hval
  obtain ⟨e, heMem, heDesc⟩ := hasFormSpec_sound hhas
  obtain ⟨hlt, forms, form, hparse, hformMem, hextr, hfw⟩ := allRuleEntries_sound e heMem
  rw [heDesc] at hextr hfw
  unfold extractFormDesc at hextr
  cases hscan : scanPatToks {} form.pattern with
  | none => rw [hscan] at hextr; cases hextr
  | some stEnd =>
    rw [hscan] at hextr; dsimp only at hextr
    cases hroles : collectOpRoles form.operands with
    | none => rw [hroles] at hextr; cases hextr
    | some roles =>
      rw [hroles] at hextr
      dsimp only [bind, Option.bind] at hextr
      by_cases hbad :
          (!((stEnd.modIs3? == some false) == stEnd.seenModrmNt) ||
            !(form.space == (if stEnd.seenEvex then .evex
                else if stEnd.seenVex then .vex else .legacy) &&
              (stEnd.seenEvex == rolesUseZmm roles) && !(stEnd.seenEvex && stEnd.seenVex)) ||
            !(if stEnd.seenVex || stEnd.seenEvex then
                form.mapNo == stEnd.reqMap?.getD 1 && stEnd.req66?.isNone && !stEnd.reqF3
              else
                form.mapNo == expectedLegacyMap stEnd.opcodes &&
                  stEnd.reqMap?.all (· == form.mapNo)) ||
            !(if stEnd.seenEvex then
                stEnd.seenVexVl && stEnd.vexVl == 2
              else if stEnd.seenVex then
                if isVexLigIclass form.iclass then
                  !stEnd.seenVexVl && !rolesUseYmm roles
                else
                  stEnd.seenVexVl && stEnd.vexVl == (if rolesUseYmm roles then 1 else 0)
              else
                !stEnd.seenVexVl) ||
            !(if stEnd.seenEvex && stEnd.modIs3? == some false then
                (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale form.iclass
              else
                stEnd.evexEsize == 0 && stEnd.evexNelem == 0)) = true
      · simp only [hbad, ↓reduceIte] at hextr; cases hextr
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hextr
        cases hvxnr :
            (stEnd.reqNoRexB !=
              (!stEnd.seenVex && !stEnd.seenEvex && roles.isEmpty && stEnd.opcodes == [0x90] &&
                form.iclass == "NOP")) with
        | true => simp [hvxnr] at hextr
        | false =>
        cases himm66c :
            (stEnd.seenImmune66 != (form.iclass == "ADCX" || form.iclass == "ADOX")) with
        | true => simp [hvxnr, himm66c] at hextr
        | false =>
        cases himm66ok :
            (stEnd.seenImmune66 &&
              (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
               stEnd.opcodes != [0x0F, 0x38, 0xF6])) with
        | true => simp [hvxnr, himm66c, himm66ok] at hextr
        | false =>
        cases href66c :
            (stEnd.seenRefining66 != (rolesHasVec roles && isRefining66Iclass form.iclass)) with
        | true => simp [hvxnr, himm66c, himm66ok, href66c] at hextr
        | false =>
        cases href66ok :
            (stEnd.seenRefining66 &&
              (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
               stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) with
        | true => simp [hvxnr, himm66c, himm66ok, href66c, href66ok] at hextr
        | false =>
        simp only [hvxnr, himm66c, himm66ok, href66c, href66ok, Bool.false_eq_true, ↓reduceIte,
          pure, Option.some.injEq] at hextr
        have hchecks := hbad
        have hdk : d.key =
            { iclass := form.iclass, isVex := stEnd.seenVex, opcodes := stEnd.opcodes
            , srmBase? := stEnd.srmBase?, modIs3? := stEnd.modIs3?, regFixed? := stEnd.regFixed?
            , req66? := stEnd.req66?, reqF3 := stEnd.reqF3, reqRexW? := stEnd.reqRexW?
            , vexPp := stEnd.vexPp, immShape := stEnd.immShape } := by
          rw [← hextr]
        have hic : d.key.iclass = form.iclass := by rw [hdk]
        have heOpc : d.key.opcodes = stEnd.opcodes := by rw [hdk]
        have heSrm : d.key.srmBase? = stEnd.srmBase? := by rw [hdk]
        have heMod : d.key.modIs3? = stEnd.modIs3? := by rw [hdk]
        have heReg : d.key.regFixed? = stEnd.regFixed? := by rw [hdk]
        have heImm : d.key.immShape = stEnd.immShape := by rw [hdk]
        have heVex : stEnd.seenVex = d.key.isVex := by rw [hdk]
        have he66 : stEnd.req66? = d.key.req66? := by rw [hdk]
        have heF3 : stEnd.reqF3 = d.key.reqF3 := by rw [hdk]
        have heW : stEnd.reqRexW? = d.key.reqRexW? := by rw [hdk]
        have hePp : stEnd.vexPp = d.key.vexPp := by rw [hdk]
        have heMapNo : d.mapNo = form.mapNo := by rw [← hextr]
        have heNovsr : stEnd.reqNovsr = d.reqNovsr := by rw [← hextr]
        have heDf : stEnd.hasDf64 = d.hasDf64 := by rw [← hextr]
        have heF64 : stEnd.hasForce64 = d.hasForce64 := by rw [← hextr]
        have heRoles : d.roles = roles := by rw [← hextr]
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hchecks
        have hokMod : (stEnd.modIs3? == some false) = stEnd.seenModrmNt := by
          have h1 := hchecks.1.1.1.1
          cases hm : (stEnd.modIs3? == some false) == stEnd.seenModrmNt
          · simp [hm] at h1
          · exact beq_iff_eq.mp hm
        have hokSpaceAll :
            (form.space == (if stEnd.seenEvex then .evex
                else if stEnd.seenVex then .vex else .legacy) &&
              (stEnd.seenEvex == rolesUseZmm roles) && !(stEnd.seenEvex && stEnd.seenVex)) =
              true :=
          by simpa only [Bool.not_eq_false'] using hchecks.1.1.1.2
        simp only [Bool.and_eq_true, beq_iff_eq] at hokSpaceAll
        have hokSpace : form.space = (if stEnd.seenEvex then .evex
            else if stEnd.seenVex then .vex else .legacy) := hokSpaceAll.1.1
        have heEvex : stEnd.seenEvex = rolesUseZmm d.roles := by
          rw [heRoles]; exact hokSpaceAll.1.2
        have heDisj : !(d.key.isVex && rolesUseZmm d.roles) = true := by
          have h := hokSpaceAll.2
          rw [heVex, heEvex, Bool.and_comm] at h; exact h
        have heScale : (if rolesUseZmm d.roles && stEnd.modIs3? == some false then
              (stEnd.evexEsize * stEnd.evexNelem) / 8 == descExpectedDispScale d.key.iclass
            else stEnd.evexEsize == 0 && stEnd.evexNelem == 0) = true := by
          rw [← heEvex, hic]
          simpa only [Bool.not_eq_false'] using hchecks.2
        have heNoRexB : stEnd.reqNoRexB =
            (!d.key.isVex && !rolesUseZmm d.roles && d.roles.isEmpty && d.key.opcodes == [0x90] &&
              d.key.iclass == "NOP") := by
          have hbeq : stEnd.reqNoRexB =
              (!stEnd.seenVex && !stEnd.seenEvex && roles.isEmpty && stEnd.opcodes == [0x90] &&
                form.iclass == "NOP") := by
            cases ha : stEnd.reqNoRexB <;>
              cases hb : (!stEnd.seenVex && !stEnd.seenEvex && roles.isEmpty &&
                stEnd.opcodes == [0x90] && form.iclass == "NOP") <;>
              first | rfl | (rw [ha, hb] at hvxnr; cases hvxnr)
          simpa [heVex, heEvex, heRoles, heOpc, hic] using hbeq
        have heImm66 : stEnd.seenImmune66 =
            (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") := by
          have hbeq : stEnd.seenImmune66 =
              (form.iclass == "ADCX" || form.iclass == "ADOX") := by
            cases ha : stEnd.seenImmune66 <;>
              cases hb : (form.iclass == "ADCX" || form.iclass == "ADOX") <;>
              first | rfl | (rw [ha, hb] at himm66c; cases himm66c)
          simpa [hic] using hbeq
        have heImm66Ok : (stEnd.seenImmune66 &&
            (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
             stEnd.opcodes != [0x0F, 0x38, 0xF6])) = false :=
          himm66ok
        have heRef66 : stEnd.seenRefining66 =
            (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) := by
          have hbeq : stEnd.seenRefining66 =
              (rolesHasVec roles && isRefining66Iclass form.iclass) := by
            cases ha : stEnd.seenRefining66 <;>
              cases hb : (rolesHasVec roles && isRefining66Iclass form.iclass) <;>
              first | rfl | (rw [ha, hb] at href66c; cases href66c)
          simpa [heRoles, hic] using hbeq
        have heRef66Ok : (stEnd.seenRefining66 &&
            (stEnd.seenVex || stEnd.seenEvex || stEnd.hasDf64 || stEnd.hasForce64 ||
             stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) = false :=
          href66ok
        have hokMap : (if stEnd.seenVex || stEnd.seenEvex then
              form.mapNo == stEnd.reqMap?.getD 1 && stEnd.req66?.isNone && !stEnd.reqF3
            else
              form.mapNo == expectedLegacyMap stEnd.opcodes &&
                stEnd.reqMap?.all (· == form.mapNo)) = true := by
          have h1 := hchecks.1.1.2
          simp only [Bool.not_eq_false', ← Bool.or_eq_true] at h1
          exact h1
        have hokVl : (if stEnd.seenEvex then
              stEnd.seenVexVl && stEnd.vexVl == 2
            else if stEnd.seenVex then
              if isVexLigIclass form.iclass then
                !stEnd.seenVexVl && !rolesUseYmm roles
              else
                stEnd.seenVexVl && stEnd.vexVl == (if rolesUseYmm roles then 1 else 0)
            else
              !stEnd.seenVexVl) = true := by
          have h1 := hchecks.1.2
          cases hv : (if stEnd.seenEvex then
              stEnd.seenVexVl && stEnd.vexVl == 2
            else if stEnd.seenVex then
              if isVexLigIclass form.iclass then
                !stEnd.seenVexVl && !rolesUseYmm roles
              else
                stEnd.seenVexVl && stEnd.vexVl == (if rolesUseYmm roles then 1 else 0)
            else
              !stEnd.seenVexVl)
          · simp [hv] at h1
          · rfl
        have heVl : if rolesUseZmm d.roles then stEnd.vexVl = 2
            else if d.key.isVex && !isVexLigIclass d.key.iclass then
              stEnd.vexVl = (if rolesUseYmm d.roles then 1 else 0)
            else stEnd.seenVexVl = false := by
          cases hz : rolesUseZmm d.roles
          · have hzf : stEnd.seenEvex = false := heEvex.trans hz
            simp only [Bool.false_eq_true, ↓reduceIte]
            simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hokVl
            cases hvx : d.key.isVex
            · have hsf : stEnd.seenVex = false := heVex.trans hvx
              simpa [hsf] using hokVl
            · have hst : stEnd.seenVex = true := heVex.trans hvx
              cases hlig : isVexLigIclass d.key.iclass
              · have hligF : isVexLigIclass form.iclass = false := hic ▸ hlig
                simp only [hst, hligF, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                  beq_iff_eq] at hokVl
                simpa [heRoles] using hokVl.2
              · have hligT : isVexLigIclass form.iclass = true := hic ▸ hlig
                simp only [hst, hligT, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hokVl
                simpa using hokVl.1
          · have hzt : stEnd.seenEvex = true := heEvex.trans hz
            simp only [↓reduceIte]
            simp only [hzt, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hokVl
            exact hokVl.2
        have heMap : if d.key.isVex || rolesUseZmm d.roles then d.mapNo = stEnd.reqMap?.getD 1
            else stEnd.reqMap?.all (· == d.mapNo) = true := by
          cases hve : (d.key.isVex || rolesUseZmm d.roles)
          · have hve' : (stEnd.seenVex || stEnd.seenEvex) = false := by
              rw [heVex, heEvex]; exact hve
            simp only [hve', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              beq_iff_eq] at hokMap
            simpa [heMapNo] using hokMap.2
          · have hve' : (stEnd.seenVex || stEnd.seenEvex) = true := by
              rw [heVex, heEvex]; exact hve
            simp only [hve', ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hokMap
            rw [heMapNo]; exact hokMap.1.1
        obtain ⟨sp, mp, env₁, hevSp, hspEq, hmpEq, hSpInv, hd0, hdw0⟩ :=
          evalSpinePrefix_of_validPacket p tail hval
        have hmeta0 := evalSpinePrefix_get_meta hevSp
        have hSpInv' : SpineEnvInv p (!d.hasDf64 && !d.hasForce64) env₁ :=
          ⟨hSpInv.1, hSpInv.2.1, hSpInv.2.2.1, hSpInv.2.2.2.1, hSpInv.2.2.2.2.1,
           fun _ => hSpInv.2.2.2.2.2.1 rfl, hSpInv.2.2.2.2.2.2⟩
        have hEnv0 : EnvAt p d isOne isRel {} env₁ :=
          ⟨hSpInv', (fun h => by cases h),
           (by cases p.srm? <;> trivial),
           (by cases p.modrm? <;> trivial),
           fun _ _ => ⟨hd0, hdw0⟩,
           (by cases hpm : p.modrm? with
               | none => trivial
               | some x => rcases x with ⟨_, rm⟩; cases rm <;> trivial),
           (fun h => by cases h), hmeta0⟩
        have hmono := scanPatToks_mono (st := {}) (by decide) (fun h => by cases h) hscan
        have hpre0 : (scanPreBytes p {}).length = (encodeSpine p.spine).length := by
          unfold scanPreBytes; dsimp only
          simp only [Option.isSome_none, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            List.append_nil]
        obtain ⟨env₂, hmatPat, hfin⟩ :=
          matchPatToks_of_scanPatToks (tail := tail) hval hmatch hnBoth heOpc heSrm heMod heReg
            heImm heDisj heVex heEvex heMap heVl he66 heF3 heW hePp heNovsr heNoRexB heDf heF64
            hokMod heImm66 heImm66Ok heRef66 heRef66Ok heScale
            form.pattern {} env₁ (by decide) (fun h => by cases h) hscan hmono hEnv0
        rw [hpre0] at hmatPat
        have hspMatch : form.space = sp := by
          have hs := hmatch_spineOk hmatch
          rw [hspEq, hokSpace, heVex, heEvex]
          cases hps : p.spine with
          | legacy _ _ _ =>
            rw [hps] at hs
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
            simp [hs.1.1.1.1.1.1.1, hs.1.1.1.1.1.1.2]
          | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
            rw [hps] at hs
            simp only [Bool.and_eq_true] at hs
            have hvt : d.key.isVex = true := hs.1.1.1.1.1.1.1
            have hnz : rolesUseZmm d.roles = false := by
              cases h : rolesUseZmm d.roles <;> simp [hvt, h] at heDisj ⊢
            simp [hvt, hnz]
          | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hps] at hs
            simp only [Bool.and_eq_true] at hs
            have hzt : rolesUseZmm d.roles = true := hs.1.1.1.1.1.1.1.1.1.1.1.1.2
            simp [hzt]
        have hmpMatch : form.mapNo = mp := by
          have hs := hmatch_spineOk hmatch
          rw [hmpEq, ← heMapNo]
          cases hps : p.spine with
          | legacy _ _ _ =>
            rw [hps] at hs
            simp only [Bool.and_eq_true, beq_iff_eq] at hs
            exact hs.1.1.1.1.1.2
          | vex3 _ _ _ _ _ _ _ | vexAvx _ _ _ _ _ _ _ _ =>
            rw [hps] at hs
            simp only [Bool.and_eq_true, beq_iff_eq] at hs
            exact hs.1.1.1.1.1.1.2
          | evex _ _ _ _ _ _ _ _ _ _ _ _ _ =>
            rw [hps] at hs
            simp only [Bool.and_eq_true, beq_iff_eq] at hs
            exact hs.1.1.1.1.1.1.1.1.1.1.1.2
        have hlenPos : 1 ≤ (encodePacket p).length := validPacket_len_pos hval
        have hlenArr : (encodePacket p).length ≤
            (ByteArray.mk (encodePacket p ++ tail).toArray).size := by
          simp only [ByteArray.size, List.size_toArray, List.length_append]
          exact Nat.le_add_right _ _
        have hmatForm : matchFormAt form sp mp env₁ (ByteArray.mk (encodePacket p ++ tail).toArray)
            (encodeSpine p.spine).length = some (env₂, (encodePacket p).length) := by
          unfold matchFormAt
          have hspB : (form.space != sp) = false := by simp [hspMatch]
          have hmpB : (form.mapNo != mp) = false := by simp [hmpMatch]
          simp only [hspB, hmpB, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hmatPat]
          have hc : (1 ≤ (encodePacket p).length && (encodePacket p).length ≤ 15 &&
              (encodePacket p).length ≤ (ByteArray.mk (encodePacket p ++ tail).toArray).size) =
              true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨hlenPos, hlen15⟩, hlenArr⟩
          simp [hc]
        refine ⟨form, env₂, ?_, hfin, heRoles ▸ hroles, hfw⟩
        have hxd := XedDecodes.mk hparse hformMem (by simpa using hevSp) hmatForm
          hlenPos hlen15 hlenArr
        simpa [hic] using hxd

public theorem encodePacket_decodes_of_desc {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    (tail : List UInt8 := [])
    (hhas : hasFormSpec d = true)
    (hval : validPacket p = true)
    (hmatch : PacketMatchesDesc p isOne isRel d = true)
    (hnBoth : isOne = true → isRel = false) :
    ∃ (form : XedForm) (env₂ : FieldEnv),
      XedDecodes (ByteArray.mk (encodePacket p ++ tail).toArray)
        { len := (encodePacket p).length
        , iclass := d.key.iclass
        , iform := form.iform
        , env := env₂
        , ops := evalFormOperands form env₂ } ∧
      FinalEnvAt p d isOne isRel env₂ ∧
      collectOpRoles form.operands = some d.roles := by
  obtain ⟨form, env₂, hxd, hfin, hroles, _⟩ :=
    encodePacket_decodes_of_desc_w tail hhas hval hmatch hnBoth
  exact ⟨form, env₂, hxd, hfin, hroles⟩

/-! ## 2. Operand Role Extraction (`RoleOpMatches`) -/

@[expose] public def RoleOpMatches (env : FieldEnv) (r : OpRole) (o : XedDecOp) : Prop :=
  OpRole.casesOn (motive := fun _ => Prop) r
    (mem := ∃ m, o.mem? = some m ∧ m = evalXedMem env)
    (reg8R :=
      o.reg? = some (resolveGpr 0 (env.get "REXR" * 8 + env.get "REG") (env.get "REX" == 1)))
    (reg8B :=
      o.reg? = some (resolveGpr 0 (env.get "REXB" * 8 + env.get "RM") (env.get "REX" == 1)))
    (reg8SB :=
      o.reg? = some (resolveGpr 0 (env.get "REXB" * 8 + env.get "SRM") (env.get "REX" == 1)))
    (regvR :=
      o.reg? = some (resolveGpr (env.get "EOSZ")
        (env.get "REXR" * 8 + env.get "REG") (env.get "REX" == 1)))
    (regvB :=
      o.reg? = some (resolveGpr (env.get "EOSZ")
        (env.get "REXB" * 8 + env.get "RM") (env.get "REX" == 1)))
    (regvSB :=
      o.reg? = some (resolveGpr (env.get "EOSZ")
        (env.get "REXB" * 8 + env.get "SRM") (env.get "REX" == 1)))
    (reg16R := o.reg? = some (resolveGpr 1 (env.get "REXR" * 8 + env.get "REG") true))
    (reg16B := o.reg? = some (resolveGpr 1 (env.get "REXB" * 8 + env.get "RM") true))
    (reg32R := o.reg? = some (resolveGpr 2 (env.get "REXR" * 8 + env.get "REG") true))
    (reg32B := o.reg? = some (resolveGpr 2 (env.get "REXB" * 8 + env.get "RM") true))
    (reg32N :=
      o.reg? = some (resolveGpr 2 (15 - ((env.get "VEXDEST3" * 8 + env.get "VEXDEST210") % 16))
        true))
    (reg64R := o.reg? = some (resolveGpr 3 (env.get "REXR" * 8 + env.get "REG") true))
    (reg64B := o.reg? = some (resolveGpr 3 (env.get "REXB" * 8 + env.get "RM") true))
    (reg64N :=
      o.reg? = some (resolveGpr 3 (15 - ((env.get "VEXDEST3" * 8 + env.get "VEXDEST210") % 16))
        true))
    (regzR :=
      o.reg? = some (resolveGpr (if env.get "EOSZ" == 1 then 1 else 2)
        (env.get "REXR" * 8 + env.get "REG") true))
    (regzB :=
      o.reg? = some (resolveGpr (if env.get "EOSZ" == 1 then 1 else 2)
        (env.get "REXB" * 8 + env.get "RM") true))
    (xmmR := o.reg? = some (xmmNames.getD (env.get "REXR" * 8 + env.get "REG") "XMM0"))
    (xmmB := o.reg? = some (xmmNames.getD (env.get "REXB" * 8 + env.get "RM") "XMM0"))
    (xmmN :=
      o.reg? = some (xmmNames.getD
        (15 - ((env.get "VEXDEST3" * 8 + env.get "VEXDEST210") % 16)) "XMM0"))
    (ymmR := o.reg? = some (ymmNames.getD (env.get "REXR" * 8 + env.get "REG") "YMM0"))
    (ymmB := o.reg? = some (ymmNames.getD (env.get "REXB" * 8 + env.get "RM") "YMM0"))
    (ymmN :=
      o.reg? = some (ymmNames.getD
        (15 - ((env.get "VEXDEST3" * 8 + env.get "VEXDEST210") % 16)) "YMM0"))
    (zmmR :=
      o.reg? = some (zmmNames.getD
        (env.get "REXR4" * 16 + (env.get "REXR" * 8 + env.get "REG")) "ZMM0"))
    (zmmB :=
      o.reg? = some (zmmNames.getD
        (env.get "REXX" * 16 + (env.get "REXB" * 8 + env.get "RM")) "ZMM0"))
    (zmmN :=
      o.reg? = some (zmmNames.getD
        (env.get "VEXDEST4" * 16 + (15 - ((env.get "VEXDEST3" * 8 + env.get "VEXDEST210") % 16)))
        "ZMM0"))
    (ymmB3 :=
      o.reg? = some (ymm32Names.getD
        (env.get "REXX" * 16 + (env.get "REXB" * 8 + env.get "RM")) "YMM0"))
    (xmmB3 :=
      o.reg? = some (xmm32Names.getD
        (env.get "REXX" * 16 + (env.get "REXB" * 8 + env.get "RM")) "XMM0"))
    (mask1 := o.reg? = some (maskNames.getD (env.get "MASK") "K0"))
    (orAX := o.reg? = some (resolveGpr (env.get "EOSZ") 0 true))
    (al := o.reg? = some "AL")
    (cl := o.reg? = some "CL")
    (imm := ∃ iv, o.imm? = some iv ∧ iv = env.get "UIMM0")
    (relbr := o.lhs = "RELBR" ∧ o.imm? = some (env.get "DISP"))

@[expose] public def evalOneOp (env : FieldEnv) (op : XedOpSpec) : XedDecOp :=
  let reg? := if op.rhs.isEmpty then none else evalOperandNt op.rhs env
  let mem? := if op.lhs == "MEM0" || op.lhs == "AGEN" then some (evalXedMem env) else none
  let imm? :=
    if op.lhs == "IMM0" then some (env.get "UIMM0")
    else if op.lhs == "RELBR" then some (env.get "DISP")
    else none
  { lhs := op.lhs, rw := op.rw, vis := op.vis, width := op.width, reg?, mem?, imm? }

private theorem ite_pos_b {α : Type} {b : Bool} (hb : b = true) (t e : α) :
    (if b then t else e) = t := by
  subst hb; rfl

private theorem ite_neg_b {α : Type} {b : Bool} (hb : ¬b = true) (t e : α) :
    (if b then t else e) = e := by
  cases b with
  | false => rfl
  | true => exact absurd rfl hb

private theorem roleOpMatches_of_opSpecToRole? (env : FieldEnv) (op : XedOpSpec) (r : OpRole)
    (h : opSpecToRole? op = some r) :
    RoleOpMatches env r (evalOneOp env op) := by
  have ndrec_const : ∀ {s : String} (v : Option OpRole) (heq : op.rhs = s),
      @Eq.ndrec_symm String s (fun _ => Option OpRole) v op.rhs heq = v := by
    intro s v heq; cases heq; rfl
  have peel_dite : ∀ {P : Prop} [inst : Decidable P] {t : P → Option OpRole}
      {e : ¬P → Option OpRole} (_ : @dite _ P inst t e = some r),
      (∀ hp : P, t hp = some r → RoleOpMatches env r (evalOneOp env op)) →
      (∀ hnp : ¬P, e hnp = some r → RoleOpMatches env r (evalOneOp env op)) →
      RoleOpMatches env r (evalOneOp env op) := by
    intro P inst t e h0 ht he
    cases inst with
    | isFalse hnp => exact he hnp h0
    | isTrue hp => exact ht hp h0
  unfold opSpecToRole? at h
  by_cases hl1 : (op.lhs == "MEM0" || op.lhs == "AGEN") = true
  · rw [ite_pos_b hl1] at h
    cases he : op.rhs.isEmpty <;> rw [he] at h
    · cases h
    · cases h; dsimp only [RoleOpMatches, evalOneOp]; rw [hl1]; exact ⟨_, rfl, rfl⟩
  · rw [ite_neg_b hl1] at h
    by_cases hl2 : (op.lhs == "IMM0") = true
    · rw [ite_pos_b hl2] at h
      cases he : op.rhs.isEmpty <;> rw [he] at h
      · cases h
      · cases h; dsimp only [RoleOpMatches, evalOneOp]; rw [hl2]; exact ⟨_, rfl, rfl⟩
    · rw [ite_neg_b hl2] at h
      by_cases hl3 : (op.lhs == "RELBR") = true
      · rw [ite_pos_b hl3] at h
        cases he : op.rhs.isEmpty <;> rw [he] at h
        · cases h
        · cases h; dsimp only [RoleOpMatches, evalOneOp]
          rw [ite_neg_b hl2, ite_pos_b hl3]
          exact ⟨beq_iff_eq.mp hl3, rfl⟩
      · rw [ite_neg_b hl3] at h
        have hne : op.rhs.isEmpty = false := by
          cases he : op.rhs.isEmpty with
          | false => rfl
          | true =>
            have hem : op.rhs = "" := by simpa using he
            rw [hem] at h; cases h
        delta opSpecToRole?.match_1 at h
        repeat' (
          refine peel_dite h (fun heq h4 => by
            clear h; rw [ndrec_const _ heq] at h4; cases h4
            dsimp only [RoleOpMatches, evalOneOp]; rw [hne, heq]; rfl) (fun _ => ?_)
          clear h; intro h)
        cases h

public section
inductive RolesMatch (env : FieldEnv) : List OpRole → List XedDecOp → Prop where
  | nil : RolesMatch env [] []
  | cons {r : OpRole} {rs : List OpRole} {o : XedDecOp} {os : List XedDecOp} :
      RoleOpMatches env r o → RolesMatch env rs os → RolesMatch env (r :: rs) (o :: os)
end

private theorem evalFormOperands_eq_map (form : XedForm) (env : FieldEnv) :
    evalFormOperands form env = form.operands.map (evalOneOp env) := rfl

private theorem collectOpRoles_evalOps (env : FieldEnv) :
    ∀ (specs : List XedOpSpec) {roles : List OpRole},
      collectOpRoles specs = some roles →
      RolesMatch env roles
        ((specs.map (evalOneOp env)).filter (fun o => o.vis != "SUPP"))
  | [], roles, hc => by
    cases hc; exact RolesMatch.nil
  | op :: rest, roles, hc => by
    change Option.bind (collectOpRoles rest) (fun tl =>
      if op.vis == "SUPP" then pure tl
      else Option.bind (opSpecToRole? op) fun r => pure (r :: tl)) = some roles at hc
    dsimp only [Option.bind] at hc
    cases htl : collectOpRoles rest with
    | none => rw [htl] at hc; cases hc
    | some tl =>
      rw [htl] at hc; dsimp only at hc
      have ih := collectOpRoles_evalOps env rest htl
      by_cases hsup : (op.vis == "SUPP") = true
      · simp only [hsup, ↓reduceIte, Option.pure_def, Option.some.injEq] at hc
        subst hc
        have hns : ((evalOneOp env op).vis != "SUPP") = false := by
          simp only [evalOneOp, bne, hsup, Bool.not_true]
        simp only [List.map_cons, List.filter_cons, hns, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · have hsupF : (op.vis == "SUPP") = false := Bool.eq_false_iff.mpr hsup
        simp only [hsupF, Bool.false_eq_true, ↓reduceIte] at hc
        cases hr : opSpecToRole? op with
        | none => rw [hr] at hc; cases hc
        | some r =>
          rw [hr] at hc; simp only [Option.pure_def, Option.some.injEq] at hc
          subst hc
          have hns : ((evalOneOp env op).vis != "SUPP") = true := by
            simp only [evalOneOp, bne, hsupF, Bool.not_false]
          simp only [List.map_cons, List.filter_cons, hns, ↓reduceIte]
          exact RolesMatch.cons (roleOpMatches_of_opSpecToRole? env op r hr) ih

private theorem rolesMatch_nil {env : FieldEnv} :
    ∀ {xs : List XedDecOp}, RolesMatch env [] xs → xs = []
  | _, .nil => rfl

private theorem rolesMatch_1 {env : FieldEnv} {r0 : OpRole} :
    ∀ {xs : List XedDecOp}, RolesMatch env [r0] xs → ∃ o0, xs = [o0] ∧ RoleOpMatches env r0 o0
  | _, .cons h0 h1 => by cases rolesMatch_nil h1; exact ⟨_, rfl, h0⟩

private theorem rolesMatch_2 {env : FieldEnv} {r0 r1 : OpRole} :
    ∀ {xs : List XedDecOp}, RolesMatch env [r0, r1] xs →
      ∃ o0 o1, xs = [o0, o1] ∧ RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1
  | _, .cons h0 h1 => by
    obtain ⟨o1, rfl, h1'⟩ := rolesMatch_1 h1
    exact ⟨_, o1, rfl, h0, h1'⟩

private theorem rolesMatch_3 {env : FieldEnv} {r0 r1 r2 : OpRole} :
    ∀ {xs : List XedDecOp}, RolesMatch env [r0, r1, r2] xs →
      ∃ o0 o1 o2, xs = [o0, o1, o2] ∧
        RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 ∧ RoleOpMatches env r2 o2
  | _, .cons h0 h1 => by
    obtain ⟨o1, o2, rfl, h1', h2'⟩ := rolesMatch_2 h1
    exact ⟨_, o1, o2, rfl, h0, h1', h2'⟩

private theorem rolesMatch_4 {env : FieldEnv} {r0 r1 r2 r3 : OpRole} :
    ∀ {xs : List XedDecOp}, RolesMatch env [r0, r1, r2, r3] xs →
      ∃ o0 o1 o2 o3, xs = [o0, o1, o2, o3] ∧
        RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 ∧
        RoleOpMatches env r2 o2 ∧ RoleOpMatches env r3 o3
  | _, .cons h0 h1 => by
    obtain ⟨o1, o2, o3, rfl, h1', h2', h3'⟩ := rolesMatch_3 h1
    exact ⟨_, o1, o2, o3, rfl, h0, h1', h2', h3'⟩

private theorem rolesMatch_5 {env : FieldEnv} {r0 r1 r2 r3 r4 : OpRole} :
    ∀ {xs : List XedDecOp}, RolesMatch env [r0, r1, r2, r3, r4] xs →
      ∃ o0 o1 o2 o3 o4, xs = [o0, o1, o2, o3, o4] ∧
        RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 ∧
        RoleOpMatches env r2 o2 ∧ RoleOpMatches env r3 o3 ∧ RoleOpMatches env r4 o4
  | _, .cons h0 h1 => by
    obtain ⟨o1, o2, o3, o4, rfl, h1', h2', h3', h4'⟩ := rolesMatch_4 h1
    exact ⟨_, o1, o2, o3, o4, rfl, h0, h1', h2', h3', h4'⟩

public theorem nonSuppOps_0 {form : XedForm} {env : FieldEnv}
    (hc : collectOpRoles form.operands = some []) :
    (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [] := by
  have hf := collectOpRoles_evalOps env form.operands hc
  rw [← evalFormOperands_eq_map] at hf
  exact rolesMatch_nil hf

public theorem nonSuppOps_1 {form : XedForm} {env : FieldEnv} {r0 : OpRole}
    (hc : collectOpRoles form.operands = some [r0]) :
    ∃ o0, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0] ∧
      RoleOpMatches env r0 o0 := by
  have hf := collectOpRoles_evalOps env form.operands hc
  rw [← evalFormOperands_eq_map] at hf
  exact rolesMatch_1 hf

public theorem nonSuppOps_2 {form : XedForm} {env : FieldEnv} {r0 r1 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1]) :
    ∃ o0 o1, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1] ∧
      RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 := by
  have hf := collectOpRoles_evalOps env form.operands hc
  rw [← evalFormOperands_eq_map] at hf
  exact rolesMatch_2 hf

public theorem nonSuppOps_3 {form : XedForm} {env : FieldEnv} {r0 r1 r2 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2]) :
    ∃ o0 o1 o2, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
      RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 ∧ RoleOpMatches env r2 o2 := by
  have hf := collectOpRoles_evalOps env form.operands hc
  rw [← evalFormOperands_eq_map] at hf
  exact rolesMatch_3 hf

public theorem nonSuppOps_5 {form : XedForm} {env : FieldEnv} {r0 r1 r2 r3 r4 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2, r3, r4]) :
    ∃ o0 o1 o2 o3 o4,
      (evalFormOperands form env).filter (fun o => o.vis != "SUPP") = [o0, o1, o2, o3, o4] ∧
      RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 ∧
      RoleOpMatches env r2 o2 ∧ RoleOpMatches env r3 o3 ∧ RoleOpMatches env r4 o4 := by
  have hf := collectOpRoles_evalOps env form.operands hc
  rw [← evalFormOperands_eq_map] at hf
  exact rolesMatch_5 hf

public theorem nonSuppOps_4 {form : XedForm} {env : FieldEnv} {r0 r1 r2 r3 : OpRole}
    (hc : collectOpRoles form.operands = some [r0, r1, r2, r3]) :
    ∃ o0 o1 o2 o3, (evalFormOperands form env).filter (fun o => o.vis != "SUPP") =
      [o0, o1, o2, o3] ∧
      RoleOpMatches env r0 o0 ∧ RoleOpMatches env r1 o1 ∧
      RoleOpMatches env r2 o2 ∧ RoleOpMatches env r3 o3 := by
  have hf := collectOpRoles_evalOps env form.operands hc
  rw [← evalFormOperands_eq_map] at hf
  cases h : (evalFormOperands form env).filter (fun o => o.vis != "SUPP") with
  | nil => rw [h] at hf; cases hf
  | cons o0 t0 =>
    rw [h] at hf; cases hf with
    | cons h0 hf1 =>
      cases t0 with
      | nil => cases hf1
      | cons o1 t1 =>
        cases hf1 with
        | cons h1 hf2 =>
          cases t1 with
          | nil => cases hf2
          | cons o2 t2 =>
            cases hf2 with
            | cons h2 hf3 =>
              cases t2 with
              | nil => cases hf3
              | cons o3 t3 =>
                cases hf3 with
                | cons h3 hf4 =>
                  cases t3 with
                  | nil => exact ⟨o0, o1, o2, o3, rfl, h0, h1, h2, h3⟩
                  | cons _ _ => cases hf4

/-! ## 3. Register, Displacement, Memory, Rm & Immediate Resolution Soundness -/

@[expose] public def widthEosz (w : Width) : Nat :=
  Width.casesOn (motive := fun _ => Nat) w (W8 := 0) (W16 := 1) (W32 := 2) (W64 := 3)

public theorem expectedEosz_mkLegacySpine (w : Width) (hF3 rBit : Bool) (rm : Rm) (e8 : Bool)
    (hw : w ≠ .W8) :
    expectedEosz (mkLegacySpine w hF3 rBit rm e8) = widthEosz w := by
  unfold mkLegacySpine mkRex? expectedEosz widthEosz
  rcases hxb : rmRexXB rm with ⟨x, b⟩
  dsimp only
  cases x <;> cases b <;>
    cases he : (rmNeed8 w rm || e8) <;> cases rBit <;>
    cases w with
    | W8 => exact absurd rfl hw
    | W16 | W32 | W64 => rfl

public theorem resolveReg64_spec {w : Width} {r : Reg w} {r64 : Reg64}
    (h : resolveReg64 r = .ok r64) : r = .low r64 w := by
  cases r with
  | low rb _ => cases h; rfl
  | ah | bh | ch | dh => cases h

public theorem resolveGpr_eq_regName (w : Width) (r64 : Reg64) (hasRex : Bool)
    (hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → hasRex = true) :
    resolveGpr (widthEosz w) (reg64Index r64) hasRex = regName w r64 := by
  cases w
  · by_cases hx : (regHi1 r64 || isLow8Rex r64) = true
    · have hh : hasRex = true := hrex8 rfl hx
      subst hh; clear hrex8
      cases r64 <;> first | exact absurd hx (by decide) | decide
    · clear hrex8
      cases r64 <;> cases hasRex <;> first | exact absurd hx (by decide) | decide
  all_goals
    clear hrex8
    cases r64 <;> cases hasRex <;> decide

public theorem gpr64Names_reg64Index (r64 : Reg64) :
    gpr64Names.getD (reg64Index r64) "RAX" = regName .W64 r64 := by
  cases r64 <;> decide

public theorem regHi1_regLo3 (r64 : Reg64) :
    (if regHi1 r64 then 1 else 0) * 8 + (regLo3 r64).toNat = reg64Index r64 := by
  cases r64 <;> decide

public theorem toNat_encScale (sc : Width) :
    1 <<< (encScale sc).toNat = sc.bytes := by
  cases sc <;> decide

private theorem int_bmod_self (v : Int) (m : Nat) (hm : 0 < m)
    (h1 : -((m / 2 : Nat) : Int) ≤ v) (h2 : v < (((m + 1) / 2 : Nat) : Int)) :
    v.bmod m = v := by
  have hc : (((m + 1) / 2 : Nat) : Int) ≤ (m : Int) := by omega
  have h1' : -((m : Int) / 2) ≤ v := by omega
  have h2' : v < ((m : Int) + 1) / 2 := by omega
  rw [Int.bmod_def]
  by_cases hv : 0 ≤ v
  · have hmod : v % (m : Int) = v := Int.emod_eq_of_lt hv (by omega)
    simp only [hmod]
    by_cases hlt : v < ((m : Int) + 1) / 2
    · simp only [hlt, ↓reduceIte]
    · omega
  · have hmod : v % (m : Int) = v + (m : Int) := by
      have := Int.emod_eq_of_lt (a := v + m) (b := m) (by omega) (by omega)
      simpa using (Int.add_emod_right v (m : Int)).symm.trans this
    simp only [hmod]
    by_cases hlt : v + (m : Int) < ((m : Int) + 1) / 2
    · omega
    · simp only [hlt, ↓reduceIte]; omega

private theorem pow2_half_eq_shift (n : Nat) (hn : 0 < n) :
    0 < 1 <<< (n - 1) ∧
    (2 ^ n / 2 : Nat) = 1 <<< (n - 1) ∧
    ((2 ^ n + 1) / 2 : Nat) = 1 <<< (n - 1) := by
  have hshPos : 0 < 1 <<< (n - 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_pos (by omega)
  have hp : (2 : Nat) ^ n = 2 * (1 <<< (n - 1)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, ← Nat.pow_succ']
    congr 1; exact (Nat.sub_add_cancel hn).symm
  exact ⟨hshPos, by rw [hp]; omega, by rw [hp]; omega⟩

private theorem int_ofNat_sub_one {a : Nat} (ha : 0 < a) :
    Int.ofNat (a - 1) = Int.ofNat a - 1 := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem int_bmod_eq_of_bounds {v : Int} {n : Nat} (hn : 0 < n)
    (hlo : -(Int.ofNat (1 <<< (n - 1))) ≤ v)
    (hhi : v ≤ Int.ofNat ((1 <<< (n - 1)) - 1)) :
    (BitVec.ofInt n v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  have ⟨hshPos, h1, h2⟩ := pow2_half_eq_shift n hn
  have hmpos : 0 < (2 : Nat) ^ n := Nat.pow_pos (by omega)
  have h1' : -(((2 ^ n / 2 : Nat) : Int)) ≤ v := by rw [h1]; exact hlo
  have h2' : v < (((2 ^ n + 1) / 2 : Nat) : Int) := by
    rw [h2, ← Int.ofNat_eq_natCast]
    rw [int_ofNat_sub_one hshPos] at hhi
    omega
  exact int_bmod_self v (2 ^ n) hmpos h1' h2'

public theorem checkSignedBits_spec {bits : Nat} {name : String} {val : Int} {bv : BitVec bits}
    (hpos : 0 < bits) (hle : bits ≤ 64) (h : checkSignedBits name bits val = .ok bv) :
    bv = BitVec.ofInt bits val ∧
    -(Int.ofNat (1 <<< (bits - 1))) ≤ val ∧ val ≤ Int.ofNat ((1 <<< (bits - 1)) - 1) ∧
    bv.signExtend 64 = BitVec.ofInt 64 val := by
  unfold checkSignedBits at h
  dsimp only at h
  by_cases hbad :
      (val < -(Int.ofNat (1 <<< (bits - 1))) ||
        Int.ofNat ((1 <<< (bits - 1)) - 1) < val) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hbad
    subst h
    have hlo : -(Int.ofNat (1 <<< (bits - 1))) ≤ val := hbad.1
    have hhi : val ≤ Int.ofNat ((1 <<< (bits - 1)) - 1) := hbad.2
    refine ⟨rfl, hlo, hhi, ?_⟩
    have hsh : 1 <<< (bits - 1) ≤ 1 <<< 63 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h64a : Int.ofNat (1 <<< (64 - 1)) = 9223372036854775808 := by decide
    have h64b : Int.ofNat ((1 <<< (64 - 1)) - 1) = 9223372036854775807 := by decide
    have hshVal : Int.ofNat (1 <<< (bits - 1)) ≤ 9223372036854775808 := by
      have := Int.ofNat_le.mpr hsh
      simpa [show Int.ofNat (1 <<< 63) = 9223372036854775808 by decide] using this
    have ⟨hshPos, h1, h2⟩ := pow2_half_eq_shift bits hpos
    have hhi1 : val ≤ Int.ofNat (1 <<< (bits - 1)) - 1 := by
      rw [int_ofNat_sub_one hshPos] at hhi; exact hhi
    have hlo64 : -(Int.ofNat (1 <<< (64 - 1))) ≤ val := by rw [h64a]; omega
    have hhi64 : val ≤ Int.ofNat ((1 <<< (64 - 1)) - 1) := by rw [h64b]; omega
    have h2' : val < (((2 ^ bits + 1) / 2 : Nat) : Int) := by
      rw [h2, ← Int.ofNat_eq_natCast]; omega
    apply BitVec.eq_of_toInt_eq
    have hmin : min 64 bits = bits := Nat.min_eq_right hle
    have hbv : (BitVec.ofInt bits val).toInt = val := int_bmod_eq_of_bounds hpos hlo hhi
    rw [BitVec.toInt_signExtend, hmin, hbv,
      int_bmod_self val (2 ^ bits) (Nat.pow_pos (by omega)) (by rw [h1]; exact hlo) h2',
      int_bmod_eq_of_bounds (by decide) hlo64 hhi64]

public theorem checkSignedBits_val_zero {bits : Nat} {name : String} {val : Int}
    {bv : BitVec bits}
    (hpos : 0 < bits) (hle : bits ≤ 64) (h : checkSignedBits name bits val = .ok bv)
    (hz : bv = 0#bits) : val = 0 := by
  obtain ⟨hb, hlo, hhi, _⟩ := checkSignedBits_spec hpos hle h
  have h1 : (BitVec.ofInt bits val).toInt = (0#bits).toInt := by rw [← hb, hz]
  rw [int_bmod_eq_of_bounds hpos hlo hhi] at h1
  simpa using h1

@[expose] public def dispNat : Disp → Nat
  | .none => 0 | .disp8 d => d.toNat | .disp32 d => d.toNat

@[expose] public def dispWidthNat : Disp → Nat
  | .none => 0 | .disp8 _ => 8 | .disp32 _ => 32

public theorem resolveDisp_spec {rb : Reg64} {c : ConstExpr} {disp : Disp}
    (h : resolveDisp rb c = .ok disp) :
    validMemAddr (.baseDisp rb disp) = true ∧
    xedDispMatches c (dispNat disp) (dispWidthNat disp) := by
  unfold resolveDisp at h
  simp only [bind, Except.bind] at h
  cases hev : evalConstInt c with
  | error _ => rw [hev] at h; cases h
  | ok v =>
    rw [hev] at h; dsimp only at h
    cases hc : checkSignedBits "disp32" 32 v with
    | error _ => rw [hc] at h; cases h
    | ok d32 =>
      rw [hc] at h; dsimp only at h
      obtain ⟨hd32, hlo32, hhi32, hse32⟩ := checkSignedBits_spec (by decide) (by decide) hc
      by_cases hz : (d32 == 0#32) = true
      · simp only [hz, ↓reduceIte] at h
        have hv0 : v = 0 := checkSignedBits_val_zero (by decide) (by decide) hc (beq_iff_eq.mp hz)
        subst hv0
        by_cases hrbp : (rb == .rbp || rb == .r13) = true
        · simp only [hrbp, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨rfl, 0, hev, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        · have hrbpF : (rb == .rbp || rb == .r13) = false := Bool.eq_false_iff.mpr hrbp
          simp only [hrbpF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hvd : validMemAddr (.baseDisp rb .none) = true := by
            simp only [validMemAddr, Bool.and_eq_true]
            cases rb <;> first | exact absurd hrbpF (by decide) | decide
          exact ⟨hvd, 0, hev, Or.inl ⟨rfl, rfl⟩⟩
      · have hzF : (d32 == 0#32) = false := Bool.eq_false_iff.mpr hz
        simp only [hzF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h8 : (-128 ≤ v && v ≤ 127) = true
        · simp only [h8, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h8
          have hsh8 : Int.ofNat (1 <<< (8 - 1)) = 128 := by decide
          have hsh8' : Int.ofNat ((1 <<< (8 - 1)) - 1) = 127 := by decide
          have hsh64 : Int.ofNat (1 <<< (64 - 1)) = 9223372036854775808 := by decide
          have hsh64' : Int.ofNat ((1 <<< (64 - 1)) - 1) = 9223372036854775807 := by decide
          have hse8 :
              (BitVec.ofNat 8 (BitVec.ofInt 8 v).toNat).signExtend 64 = BitVec.ofInt 64 v := by
            simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            apply BitVec.eq_of_toInt_eq
            have hmin : min 64 8 = 8 := by decide
            have hbv8 : (BitVec.ofInt 8 v).toInt = v :=
              int_bmod_eq_of_bounds (n := 8) (by decide) (by omega) (by omega)
            rw [BitVec.toInt_signExtend, hmin, hbv8,
              int_bmod_self v (2 ^ 8) (by omega) (by omega) (by omega),
              int_bmod_eq_of_bounds (n := 64) (by decide) (by omega) (by omega)]
          exact ⟨rfl, v, hev, Or.inr (Or.inl ⟨rfl, by dsimp only [dispNat]; rw [hse8]; simp⟩)⟩
        · have h8F : (-128 ≤ v && v ≤ 127) = false := Bool.eq_false_iff.mpr h8
          simp only [h8F, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hse : (BitVec.ofNat 32 d32.toNat).signExtend 64 = BitVec.ofInt 64 v := by
            simpa [BitVec.ofNat_toNat] using hse32
          exact ⟨rfl, v, hev, Or.inr (Or.inr ⟨rfl, hse⟩)⟩

public theorem resolveDispScaled_spec {scale : Nat} {rb : Reg64} {c : ConstExpr} {disp : Disp}
    (h : resolveDispScaled scale rb c = .ok disp) :
    validMemAddr (.baseDisp rb disp) = true ∧
    xedDispMatches c (dispNat disp) (dispWidthNat disp) scale := by
  unfold resolveDispScaled at h
  simp only [bind, Except.bind] at h
  cases hev : evalConstInt c with
  | error _ => rw [hev] at h; cases h
  | ok v =>
    rw [hev] at h; dsimp only at h
    cases hc : checkSignedBits "disp32" 32 v with
    | error _ => rw [hc] at h; cases h
    | ok d32 =>
      rw [hc] at h; dsimp only at h
      obtain ⟨hd32, hlo32, hhi32, hse32⟩ := checkSignedBits_spec (by decide) (by decide) hc
      by_cases hz : (d32 == 0#32) = true
      · simp only [hz, ↓reduceIte] at h
        have hv0 : v = 0 := checkSignedBits_val_zero (by decide) (by decide) hc (beq_iff_eq.mp hz)
        subst hv0
        by_cases hrbp : (rb == .rbp || rb == .r13) = true
        · simp only [hrbp, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨rfl, 0, hev, Or.inr (Or.inl ⟨rfl, by dsimp only [dispNat]; simp⟩)⟩
        · have hrbpF : (rb == .rbp || rb == .r13) = false := Bool.eq_false_iff.mpr hrbp
          simp only [hrbpF, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hvd : validMemAddr (.baseDisp rb .none) = true := by
            simp only [validMemAddr, Bool.and_eq_true]
            cases rb <;> first | exact absurd hrbpF (by decide) | decide
          exact ⟨hvd, 0, hev, Or.inl ⟨rfl, rfl⟩⟩
      · have hzF : (d32 == 0#32) = false := Bool.eq_false_iff.mpr hz
        simp only [hzF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h8 : (scale > 0 && v % (scale : Int) == 0 &&
            -128 ≤ v / (scale : Int) && v / (scale : Int) ≤ 127) = true
        · simp only [h8, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h8
          obtain ⟨⟨⟨hpos, hmod⟩, hlo⟩, hhi⟩ := h8
          let q : Int := v / (scale : Int)
          have hqmul : q * (scale : Int) = v := by
            have hdiv := Int.mul_ediv_add_emod v (scale : Int)
            rw [hmod, Int.add_zero, Int.mul_comm] at hdiv
            exact hdiv
          have hsh8 : Int.ofNat (1 <<< (8 - 1)) = 128 := by decide
          have hsh8' : Int.ofNat ((1 <<< (8 - 1)) - 1) = 127 := by decide
          have hsh64 : Int.ofNat (1 <<< (64 - 1)) = 9223372036854775808 := by decide
          have hsh64' : Int.ofNat ((1 <<< (64 - 1)) - 1) = 9223372036854775807 := by decide
          have hse8 :
              (BitVec.ofNat 8 (BitVec.ofInt 8 q).toNat).signExtend 64 = BitVec.ofInt 64 q := by
            simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            apply BitVec.eq_of_toInt_eq
            have hmin : min 64 8 = 8 := by decide
            have hbv8 : (BitVec.ofInt 8 q).toInt = q :=
              int_bmod_eq_of_bounds (n := 8) (by decide) (by omega) (by omega)
            rw [BitVec.toInt_signExtend, hmin, hbv8,
              int_bmod_self q (2 ^ 8) (by omega) (by omega) (by omega),
              int_bmod_eq_of_bounds (n := 64) (by decide) (by omega) (by omega)]
          have hprod :
              (BitVec.ofNat 8 (BitVec.ofInt 8 q).toNat).signExtend 64 * BitVec.ofNat 64 scale =
                BitVec.ofInt 64 v := by
            rw [hse8, ← BitVec.ofInt_natCast, ← BitVec.ofInt_mul, hqmul]
          exact ⟨rfl, v, hev, Or.inr (Or.inl ⟨rfl, hprod⟩)⟩
        · have h8F : (scale > 0 && v % (scale : Int) == 0 &&
              -128 ≤ v / (scale : Int) && v / (scale : Int) ≤ 127) = false :=
            Bool.eq_false_iff.mpr h8
          simp only [h8F, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hse : (BitVec.ofNat 32 d32.toNat).signExtend 64 = BitVec.ofInt 64 v := by
            simpa [BitVec.ofNat_toNat] using hse32
          exact ⟨rfl, v, hev, Or.inr (Or.inr ⟨rfl, hse⟩)⟩

private theorem expectedXedMem_baseDisp_fields (rb : Reg64) (disp : Disp) :
    (expectedXedMem (.baseDisp rb disp)).disp = dispNat disp ∧
    (expectedXedMem (.baseDisp rb disp)).dispWidth = dispWidthNat disp := by
  cases disp <;> exact ⟨rfl, rfl⟩

private theorem expectedXedMem_sib_fields (rb ri : Reg64) (sc : Width) (disp : Disp) :
    (expectedXedMem (.sib rb ri sc disp)).disp = dispNat disp ∧
    (expectedXedMem (.sib rb ri sc disp)).dispWidth = dispWidthNat disp := by
  cases disp <;> exact ⟨rfl, rfl⟩

private theorem validMemAddr_sib_of_baseDisp {rb ri : Reg64} {sc : Width} {disp : Disp}
    (hb : validMemAddr (.baseDisp rb disp) = true) (hi : (ri != .rsp) = true) :
    validMemAddr (.sib rb ri sc disp) = true := by
  cases disp <;> simp only [validMemAddr, Bool.and_eq_true] at hb ⊢ <;>
    first | exact ⟨hb, hi⟩ | exact hi

public theorem resolveMemAddrScaled_spec {scale : Nat}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {insLen : Nat} {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddrScaled scale resRip insLen a = .ok ma)
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hrip : ∀ c d32, a.base = some .rip → a.idx = none → resRip insLen c = .ok d32 →
      match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    validMemAddr ma = true ∧
    xedMemMatches a (expectedXedMemScaled scale ma) pc sz labels := by
  unfold resolveMemAddrScaled at h
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => rw [hb, hi] at h; cases h
    | some idx =>
      rw [hb, hi] at h; dsimp only at h
      rcases idx with ⟨ri, sc⟩
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h
      · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
        simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        cases hev : evalConstInt a.disp with
        | error _ => rw [hev] at h; cases h
        | ok v =>
          rw [hev] at h; dsimp only at h
          cases hc : checkSignedBits "idxOnly disp32" 32 v with
          | error _ => rw [hc] at h; cases h
          | ok d32 =>
            rw [hc] at h; simp only [Except.ok.injEq] at h; subst h
            obtain ⟨_, _, _, hse32⟩ := checkSignedBits_spec (by decide) (by decide) hc
            have hne : ri ≠ .rsp := by
              intro heq; subst heq; cases hrspF
            refine ⟨by simp [validMemAddr, bne, hrspF], ?_⟩
            unfold xedMemMatches; rw [hb, hi]
            refine ⟨rfl, by dsimp only [expectedXedMemScaled]; rw [gpr64Names_reg64Index],
              by dsimp only [expectedXedMemScaled]; rw [toNat_encScale], hne, rfl,
              v, hev, by simpa [expectedXedMemScaled, BitVec.ofNat_toNat] using hse32⟩
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h; cases h
      | none =>
        rw [hb, hi] at h; simp only [bind, Except.bind] at h
        cases hr : resRip insLen a.disp with
        | error _ => rw [hr] at h; cases h
        | ok d32 =>
          rw [hr] at h; simp only [Except.ok.injEq] at h; subst h
          refine ⟨rfl, ?_⟩
          unfold xedMemMatches; rw [hb, hi]
          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
          have hr' := hrip a.disp d32 hb hi hr
          simp only [expectedXedMemScaled, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact hr'
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h; simp only [bind, Except.bind] at h
        cases hd : resolveDispScaled scale rb a.disp with
        | error _ => rw [hd] at h; cases h
        | ok disp =>
          rw [hd] at h; simp only [Except.ok.injEq] at h; subst h
          obtain ⟨hvd, hdm⟩ := resolveDispScaled_spec hd
          refine ⟨hvd, ?_⟩
          unfold xedMemMatches; rw [hb, hi]
          refine ⟨by dsimp only [expectedXedMemScaled]; rw [gpr64Names_reg64Index], rfl, rfl,
            (fun _ hc => by cases hc), ?_⟩
          cases disp <;> exact hdm
      | some idx =>
        rw [hb, hi] at h; dsimp only at h
        rcases idx with ⟨ri, sc⟩
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h
        · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
          simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hd : resolveDispScaled scale rb a.disp with
          | error _ => rw [hd] at h; cases h
          | ok disp =>
            rw [hd] at h; simp only [Except.ok.injEq] at h; subst h
            obtain ⟨hvd, hdm⟩ := resolveDispScaled_spec hd
            have hne : ri ≠ .rsp := by
              intro heq; subst heq; cases hrspF
            refine ⟨validMemAddr_sib_of_baseDisp hvd (by simp [bne, hrspF]), ?_⟩
            unfold xedMemMatches; rw [hb, hi]
            refine ⟨by dsimp only [expectedXedMemScaled]; rw [gpr64Names_reg64Index],
              by dsimp only [expectedXedMemScaled]; rw [gpr64Names_reg64Index]; rfl,
              by dsimp only [expectedXedMemScaled]; rw [toNat_encScale],
              (fun _ heq => by cases heq; exact hne), ?_⟩
            cases disp <;> exact hdm

public theorem resolveMemAddr_spec {resRip : Nat → ConstExpr → Except String (BitVec 32)}
    {insLen : Nat} {a : AddrExpr} {ma : MemAddr}
    (h : resolveMemAddr resRip insLen a = .ok ma)
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hrip : ∀ c d32, a.base = some .rip → a.idx = none → resRip insLen c = .ok d32 →
      match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v) :
    validMemAddr ma = true ∧
    xedMemMatches a (expectedXedMem ma) pc sz labels := by
  unfold resolveMemAddr at h
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => rw [hb, hi] at h; cases h
    | some idx =>
      rw [hb, hi] at h; dsimp only at h
      rcases idx with ⟨ri, sc⟩
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h
      · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
        simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
        cases hev : evalConstInt a.disp with
        | error _ => rw [hev] at h; cases h
        | ok v =>
          rw [hev] at h; dsimp only at h
          cases hc : checkSignedBits "idxOnly disp32" 32 v with
          | error _ => rw [hc] at h; cases h
          | ok d32 =>
            rw [hc] at h; simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨_, _, _, hse32⟩ := checkSignedBits_spec (by decide) (by decide) hc
            have hne : (ri != .rsp) = true := by
              cases ri <;> first | exact absurd hrspF (by decide) | decide
            have hne' : ri ≠ .rsp := by
              cases ri <;> first | exact absurd hrspF (by decide) | decide
            refine ⟨by simp [validMemAddr, hne], ?_⟩
            unfold xedMemMatches
            rw [hb, hi]
            dsimp only [expectedXedMem, expectedXedMemScaled]
            rw [gpr64Names_reg64Index, toNat_encScale]
            simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
            exact ⟨trivial, trivial, trivial, hne', trivial, v, hev, hse32⟩
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h; cases h
      | none =>
        rw [hb, hi] at h; dsimp only [bind, Except.bind] at h
        cases hr : resRip insLen a.disp with
        | error _ => rw [hr] at h; cases h
        | ok d32 =>
          rw [hr] at h; simp only [Except.ok.injEq] at h
          subst h
          refine ⟨rfl, ?_⟩
          unfold xedMemMatches
          rw [hb, hi]
          simp only [expectedXedMem, expectedXedMemScaled, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact ⟨trivial, trivial, trivial, trivial, hrip a.disp d32 hb hi hr⟩
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h; dsimp only [bind, Except.bind] at h
        cases hd : resolveDisp rb a.disp with
        | error _ => rw [hd] at h; cases h
        | ok disp =>
          rw [hd] at h; simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨hvd, hdm⟩ := resolveDisp_spec hd
          refine ⟨hvd, ?_⟩
          unfold xedMemMatches
          rw [hb, hi]
          refine ⟨by dsimp only [expectedXedMem, expectedXedMemScaled]; rw [gpr64Names_reg64Index],
            rfl, rfl,
            (fun i hbad => by cases hbad), ?_⟩
          rw [(expectedXedMem_baseDisp_fields rb disp).1,
            (expectedXedMem_baseDisp_fields rb disp).2]
          exact hdm
      | some idx =>
        rw [hb, hi] at h; dsimp only at h
        rcases idx with ⟨ri, sc⟩
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h
        · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
          simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hd : resolveDisp rb a.disp with
          | error _ => rw [hd] at h; cases h
          | ok disp =>
            rw [hd] at h; simp only [Except.ok.injEq] at h
            subst h
            obtain ⟨hvd, hdm⟩ := resolveDisp_spec hd
            have hne : (ri != .rsp) = true := by
              cases ri <;> first | exact absurd hrspF (by decide) | decide
            have hne' : ri ≠ .rsp := by
              cases ri <;> first | exact absurd hrspF (by decide) | decide
            refine ⟨validMemAddr_sib_of_baseDisp hvd hne, ?_⟩
            unfold xedMemMatches
            rw [hb, hi]
            refine ⟨by dsimp only [expectedXedMem, expectedXedMemScaled]
                       rw [gpr64Names_reg64Index],
              by dsimp only [expectedXedMem, expectedXedMemScaled]; rw [gpr64Names_reg64Index]; rfl,
              by dsimp only [expectedXedMem, expectedXedMemScaled]; rw [toNat_encScale],
              (fun i hi => by cases hi; exact hne'), ?_⟩
            rw [(expectedXedMem_sib_fields rb ri sc disp).1,
              (expectedXedMem_sib_fields rb ri sc disp).2]
            exact hdm

public theorem resolveMemAddr_shape_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {i1 i2 : Nat} {a : AddrExpr} {m1 m2 : MemAddr}
    (h1 : resolveMemAddr rr1 i1 a = .ok m1)
    (h2 : resolveMemAddr rr2 i2 a = .ok m2) :
    addrRexXB m1 = addrRexXB m2 ∧
    validMemAddr m1 = validMemAddr m2 ∧
    (∀ r3, (encodeMemAddr r3 m1).length = (encodeMemAddr r3 m2).length) := by
  unfold resolveMemAddr at h1 h2
  cases hb : a.base with
  | none =>
    cases hi : a.idx with
    | none => rw [hb, hi] at h1; cases h1
    | some idx =>
      rcases idx with ⟨ri, sc⟩
      rw [hb, hi] at h1 h2; dsimp only at h1 h2
      by_cases hrsp : (ri == .rsp) = true
      · simp [hrsp, bind, Except.bind] at h1
      · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
        simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
        cases hev : evalConstInt a.disp with
        | error _ => rw [hev] at h1; cases h1
        | ok v =>
          rw [hev] at h1 h2; dsimp only at h1 h2
          cases hc : checkSignedBits "idxOnly disp32" 32 v with
          | error _ => rw [hc] at h1; cases h1
          | ok d32 =>
            rw [hc] at h1 h2; simp only [Except.ok.injEq] at h1 h2
            subst h1; subst h2; exact ⟨rfl, rfl, fun _ => rfl⟩
  | some b =>
    cases b with
    | rip =>
      cases hi : a.idx with
      | some _ => rw [hb, hi] at h1; cases h1
      | none =>
        rw [hb, hi] at h1 h2; dsimp only [bind, Except.bind] at h1 h2
        cases r1 : rr1 i1 a.disp with
        | error _ => rw [r1] at h1; cases h1
        | ok d1 =>
          rw [r1] at h1; simp only [Except.ok.injEq] at h1; subst h1
          cases r2 : rr2 i2 a.disp with
          | error _ => rw [r2] at h2; cases h2
          | ok d2 =>
            rw [r2] at h2; simp only [Except.ok.injEq] at h2; subst h2
            exact ⟨rfl, rfl, fun _ => by simp [encodeMemAddr, u32LE]⟩
    | reg rb =>
      cases hi : a.idx with
      | none =>
        rw [hb, hi] at h1 h2; dsimp only [bind, Except.bind] at h1 h2
        cases hd : resolveDisp rb a.disp with
        | error _ => rw [hd] at h1; cases h1
        | ok disp =>
          rw [hd] at h1 h2; simp only [Except.ok.injEq] at h1 h2
          subst h1; subst h2; exact ⟨rfl, rfl, fun _ => rfl⟩
      | some idx =>
        rcases idx with ⟨ri, sc⟩
        rw [hb, hi] at h1 h2; dsimp only at h1 h2
        by_cases hrsp : (ri == .rsp) = true
        · simp [hrsp, bind, Except.bind] at h1
        · have hrspF : (ri == .rsp) = false := Bool.eq_false_iff.mpr hrsp
          simp only [hrspF, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h1 h2
          cases hd : resolveDisp rb a.disp with
          | error _ => rw [hd] at h1; cases h1
          | ok disp =>
            rw [hd] at h1 h2; simp only [Except.ok.injEq] at h1 h2
            subst h1; subst h2; exact ⟨rfl, rfl, fun _ => rfl⟩

public theorem resolveRm_shape_eq {rr1 rr2 : Nat → ConstExpr → Except String (BitVec 32)}
    {i1 i2 : Nat} {w : Width} {rm : RegOrMem w} {r1 r2 : Rm}
    (h1 : resolveRm rr1 i1 rm = .ok r1)
    (h2 : resolveRm rr2 i2 rm = .ok r2) :
    rmRexXB r1 = rmRexXB r2 ∧
    rmNeed8 w r1 = rmNeed8 w r2 ∧
    validRm r1 = validRm r2 ∧
    (∀ r3, (encodeRm r3 r1).length = (encodeRm r3 r2).length) ∧
    (r1 == .reg .rax) = (r2 == .reg .rax) := by
  cases rm with
  | reg r =>
    dsimp only [resolveRm, bind, Except.bind] at h1 h2
    cases hrg : resolveReg64 r with
    | error _ => rw [hrg] at h1; cases h1
    | ok r64 =>
      rw [hrg] at h1 h2
      cases h1; cases h2; exact ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩
  | mem a =>
    dsimp only [resolveRm, bind, Except.bind] at h1 h2
    cases hm1 : resolveMemAddr rr1 i1 a with
    | error _ => rw [hm1] at h1; cases h1
    | ok m1 =>
      rw [hm1] at h1; simp only [Except.ok.injEq] at h1; subst h1
      cases hm2 : resolveMemAddr rr2 i2 a with
      | error _ => rw [hm2] at h2; cases h2
      | ok m2 =>
        rw [hm2] at h2; simp only [Except.ok.injEq] at h2; subst h2
        obtain ⟨hxb, hv, hl⟩ := resolveMemAddr_shape_eq hm1 hm2
        have h1n : (Rm.mem m1 == Rm.reg .rax) = false := beq_false_of_ne (fun h => by cases h)
        have h2n : (Rm.mem m2 == Rm.reg .rax) = false := beq_false_of_ne (fun h => by cases h)
        exact ⟨hxb, rfl, hv, hl, by rw [h1n, h2n]⟩

public theorem withRipEst_spec
    {mk : (Nat → ConstExpr → Except String (BitVec 32)) → Except String EncPacket}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {p : EncPacket}
    (h : withRipEst mk resRip = .ok p)
    (hlen : ∀ rr1 rr2 p1 p2, mk rr1 = .ok p1 → mk rr2 = .ok p2 →
      (encodePacket p1).length = (encodePacket p2).length) :
    ∃ p0, mk (fun _ _ => .ok 0#32) = .ok p0 ∧
      mk (fun _ disp => resRip (encodePacket p).length disp) = .ok p := by
  unfold withRipEst at h
  dsimp only [bind, Except.bind] at h
  cases h0 : mk (fun _ _ => .ok 0#32) with
  | error _ => rw [h0] at h; cases h
  | ok p0 =>
    rw [h0] at h; dsimp only at h
    rw [hlen _ _ p0 p h0 h] at h
    exact ⟨p0, rfl, h⟩

public theorem resolveImmVal_spec {w : Width} {c : ConstExpr} {iv : BitVec 32}
    (h : resolveImmVal w c = .ok iv) :
    ∃ v : Int, evalConstInt c = .ok v ∧
      (w = .W8 → iv.truncate 8 = BitVec.ofInt 8 v) ∧
      (w = .W16 → iv.truncate 16 = BitVec.ofInt 16 v) ∧
      (w = .W32 → iv = BitVec.ofInt 32 v) ∧
      (w = .W64 → iv.signExtend 64 = BitVec.ofInt 64 v) := by
  unfold resolveImmVal at h
  simp only [bind, Except.bind] at h
  cases hev : evalConstInt c with
  | error _ => rw [hev] at h; cases h
  | ok v =>
    rw [hev] at h; dsimp only at h
    cases w
    · simp only [Except.ok.injEq] at h; subst h
      refine ⟨v, rfl, ?_, fun hbad => absurd hbad (by decide), fun hbad => absurd hbad (by decide),
        fun hbad => absurd hbad (by decide)⟩
      intro _
      have htrunc : (((BitVec.ofInt 64 v).setWidth 8).setWidth 32).truncate 8 =
          (BitVec.ofInt 64 v).setWidth 8 := by
        simp [BitVec.truncate]
      rw [htrunc]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
    · simp only [Except.ok.injEq] at h; subst h
      refine ⟨v, rfl, fun hbad => absurd hbad (by decide), ?_, fun hbad => absurd hbad (by decide),
        fun hbad => absurd hbad (by decide)⟩
      intro _
      have htrunc : (((BitVec.ofInt 64 v).setWidth 16).setWidth 32).truncate 16 =
          (BitVec.ofInt 64 v).setWidth 16 := by
        simp [BitVec.truncate]
      rw [htrunc]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
    · simp only [Except.ok.injEq] at h; subst h
      refine ⟨v, rfl, fun hbad => absurd hbad (by decide), fun hbad => absurd hbad (by decide), ?_,
        fun hbad => absurd hbad (by decide)⟩
      intro _
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega
    · dsimp only at h
      by_cases hfit : fitsImm32 (BitVec.ofInt 64 v) = true
      · simp only [hfit, ↓reduceIte, Except.ok.injEq] at h; subst h
        refine ⟨v, rfl, fun hbad => absurd hbad (by decide), fun hbad => absurd hbad (by decide),
          fun hbad => absurd hbad (by decide), ?_⟩
        intro _
        unfold fitsImm32 at hfit
        simpa [BitVec.truncate] using beq_iff_eq.mp hfit
      · simp [hfit] at h

public theorem mkImmWidth_xedImmMatches {w : Width} {c : ConstExpr} {iv : BitVec 32}
    (h : resolveImmVal w c = .ok iv) :
    xedImmMatches w
      (match mkImmWidth w iv with
       | .u8 _ => 8 | .u16 _ => 16 | .u32 _ => 32 | .u64 _ => 64 | .none => 0)
      (match mkImmWidth w iv with
       | .u8 x => x.toNat | .u16 x => x.toNat | .u32 x => x.toNat | .u64 x => x.toNat | .none => 0)
      c := by
  obtain ⟨v, hev, h8, h16, h32, h64⟩ := resolveImmVal_spec h
  cases w
  · have h8' := h8 rfl
    refine ⟨v, hev, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    dsimp only [mkImmWidth, Width.bits, BitVec.truncate] at h8' ⊢
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h8'
  · have h16' := h16 rfl
    refine ⟨v, hev, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    dsimp only [mkImmWidth, Width.bits, BitVec.truncate] at h16' ⊢
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h16'
  · have h32' := h32 rfl
    refine ⟨v, hev, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
    dsimp only [mkImmWidth, Width.bits]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h32'
  · have h64' := h64 rfl
    refine ⟨v, hev, Or.inr (Or.inr ⟨rfl, rfl, ?_⟩)⟩
    dsimp only [mkImmWidth]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact h64'

public theorem fitsImm8_xedImmMatches {w : Width} {c : ConstExpr} {iv : BitVec 32}
    (h : resolveImmVal w c = .ok iv) (hfit : fitsImm8 w iv = true) :
    xedImmMatches w 8 (iv.truncate 8).toNat c := by
  obtain ⟨v, hev, _, h16, h32, h64⟩ := resolveImmVal_spec h
  cases w
  · cases hfit
  · have h16' := h16 rfl
    dsimp only [fitsImm8, BitVec.truncate] at hfit h16' ⊢
    rw [beq_iff_eq] at hfit
    refine ⟨v, hev, Or.inl ⟨rfl, ?_⟩⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hfit]
    exact h16'
  · have h32' := h32 rfl
    dsimp only [fitsImm8, BitVec.truncate] at hfit h32' ⊢
    rw [beq_iff_eq] at hfit
    refine ⟨v, hev, Or.inl ⟨rfl, ?_⟩⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hfit]
    exact h32'
  · have h64' := h64 rfl
    dsimp only [fitsImm8, BitVec.truncate] at hfit h64' ⊢
    rw [beq_iff_eq] at hfit
    refine ⟨v, hev, Or.inl ⟨rfl, ?_⟩⟩
    have hse : (iv.setWidth 8).signExtend 64 = ((iv.setWidth 8).signExtend 32).signExtend 64 := by
      apply BitVec.eq_of_toInt_eq
      simp only [BitVec.toInt_signExtend]
      have h1 := (iv.setWidth 8).le_toInt; have h2 := (iv.setWidth 8).toInt_lt
      have hm1 : min 64 8 = 8 := by decide
      have hm2 : min 32 8 = 8 := by decide
      have hm3 : min 64 32 = 32 := by decide
      simp only [hm1, hm2, hm3, Nat.reducePow]
      rw [int_bmod_self _ 256 (by omega) (by omega) (by omega),
        int_bmod_self _ 4294967296 (by omega) (by omega) (by omega)]
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hse, hfit]
    exact h64'

public theorem resolveImm8Const_spec {nm : String} {c : ConstExpr} {v8 : BitVec 8}
    (h : resolveImm8Const nm c = .ok v8) :
    ∃ n : Int, evalConstInt c = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ v8.toNat = n.toNat := by
  unfold resolveImm8Const at h
  dsimp only [bind, Except.bind] at h
  cases hev : evalConstInt c with
  | error _ => rw [hev] at h; cases h
  | ok n =>
    rw [hev] at h; dsimp only at h
    by_cases hbad : (n < 0 || n ≥ 256) = true
    · simp only [hbad, ↓reduceIte] at h; cases h
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt, Int.not_le] at hbad
      subst h
      refine ⟨n, rfl, hbad.1, hbad.2, ?_⟩
      simp [BitVec.toNat_ofNat]
      omega

/-! ## 4. Connecting `RoleOpMatches` & `FinalEnvAt` to `XedMatchesKraken` Predicates -/

public theorem roleOp_regR_matches {env : FieldEnv}
    {o : XedDecOp} {w : Width} {r : Reg w} {r64 : Reg64}
    (hr : r = .low r64 w)
    (hrr : env.get "REXR" = (if regHi1 r64 then 1 else 0))
    (hreg : env.get "REG" = (regLo3 r64).toNat)
    (hrole : RoleOpMatches env (match w with
      | .W8 => .reg8R | .W16 => .regvR | .W32 => .regvR | .W64 => .regvR) o)
    (heosz : w ≠ .W8 → env.get "EOSZ" = widthEosz w)
    (hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hidx : env.get "REXR" * 8 + env.get "REG" = reg64Index r64 := by
    rw [hrr, hreg]; exact regHi1_regLo3 r64
  have hrex : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → (env.get "REX" == 1) = true := by
    intro hw hx; simp [hrex8 hw hx]
  cases w
  · dsimp only [RoleOpMatches] at hrole
    rw [hidx] at hrole
    exact ⟨_, hrole, r64, hr, resolveGpr_eq_regName .W8 r64 _ hrex⟩
  all_goals
    dsimp only [RoleOpMatches] at hrole
    rw [hidx, heosz (by decide)] at hrole
    exact ⟨_, hrole, r64, hr, resolveGpr_eq_regName _ r64 _ hrex⟩

public theorem roleOp_reg_fixedW_matches {env : FieldEnv} {o : XedDecOp} {w : Width}
    {r : Reg w} {r64 : Reg64}
    {role : OpRole}
    (hr : r = .low r64 w)
    (hrole : match role with
      | .reg16R => w = .W16 ∧ RoleOpMatches env .reg16R o ∧
          env.get "REXR" = (if regHi1 r64 then 1 else 0) ∧ env.get "REG" = (regLo3 r64).toNat
      | .reg16B => w = .W16 ∧ RoleOpMatches env .reg16B o ∧
          env.get "REXB" = (if regHi1 r64 then 1 else 0) ∧ env.get "RM" = (regLo3 r64).toNat
      | .reg32R => w = .W32 ∧ RoleOpMatches env .reg32R o ∧
          env.get "REXR" = (if regHi1 r64 then 1 else 0) ∧ env.get "REG" = (regLo3 r64).toNat
      | .regzR => w = .W32 ∧ env.get "EOSZ" ≠ 1 ∧ RoleOpMatches env .regzR o ∧
          env.get "REXR" = (if regHi1 r64 then 1 else 0) ∧ env.get "REG" = (regLo3 r64).toNat
      | .reg32B => w = .W32 ∧ RoleOpMatches env .reg32B o ∧
          env.get "REXB" = (if regHi1 r64 then 1 else 0) ∧ env.get "RM" = (regLo3 r64).toNat
      | .regzB => w = .W32 ∧ env.get "EOSZ" ≠ 1 ∧ RoleOpMatches env .regzB o ∧
          env.get "REXB" = (if regHi1 r64 then 1 else 0) ∧ env.get "RM" = (regLo3 r64).toNat
      | .reg32N => w = .W32 ∧ RoleOpMatches env .reg32N o ∧
          env.get "VEXDEST3" = ((15 - (encReg64 r64).toNat) / 8) % 2 ∧
          env.get "VEXDEST210" = (15 - (encReg64 r64).toNat) % 8
      | .reg64R => w = .W64 ∧ RoleOpMatches env .reg64R o ∧
          env.get "REXR" = (if regHi1 r64 then 1 else 0) ∧ env.get "REG" = (regLo3 r64).toNat
      | .reg64B => w = .W64 ∧ RoleOpMatches env .reg64B o ∧
          env.get "REXB" = (if regHi1 r64 then 1 else 0) ∧ env.get "RM" = (regLo3 r64).toNat
      | .reg64N => w = .W64 ∧ RoleOpMatches env .reg64N o ∧
          env.get "VEXDEST3" = ((15 - (encReg64 r64).toNat) / 8) % 2 ∧
          env.get "VEXDEST210" = (15 - (encReg64 r64).toNat) % 8
      | .orAX => r64 = .rax ∧ RoleOpMatches env .orAX o ∧ env.get "EOSZ" = widthEosz w
      | .al => w = .W8 ∧ r64 = .rax ∧ RoleOpMatches env .al o
      | _ => False) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hvvvv : 15 - ((((15 - (encReg64 r64).toNat) / 8) % 2 * 8 +
      (15 - (encReg64 r64).toNat) % 8) % 16) = reg64Index r64 := by
    have hlt : (encReg64 r64).toNat = reg64Index r64 := by cases r64 <;> decide
    have h16 : reg64Index r64 < 16 := by cases r64 <;> decide
    rw [hlt]; omega
  cases role with
  | reg16R | reg16B =>
    rcases hrole with ⟨rfl, hm, h1, h2⟩; dsimp only [RoleOpMatches] at hm
    rw [h1, h2, regHi1_regLo3] at hm
    exact ⟨_, hm, r64, hr, resolveGpr_eq_regName .W16 r64 true (fun h => by cases h)⟩
  | reg32R | reg32B =>
    rcases hrole with ⟨rfl, hm, h1, h2⟩; dsimp only [RoleOpMatches] at hm
    rw [h1, h2, regHi1_regLo3] at hm
    exact ⟨_, hm, r64, hr, resolveGpr_eq_regName .W32 r64 true (fun h => by cases h)⟩
  | regzR | regzB =>
    rcases hrole with ⟨rfl, he1, hm, h1, h2⟩; dsimp only [RoleOpMatches] at hm
    have hne1 : (env.get "EOSZ" == 1) = false := beq_false_of_ne he1
    rw [hne1, h1, h2, regHi1_regLo3] at hm
    exact ⟨_, hm, r64, hr, resolveGpr_eq_regName .W32 r64 true (fun h => by cases h)⟩
  | reg64R | reg64B =>
    rcases hrole with ⟨rfl, hm, h1, h2⟩; dsimp only [RoleOpMatches] at hm
    rw [h1, h2, regHi1_regLo3] at hm
    exact ⟨_, hm, r64, hr, resolveGpr_eq_regName .W64 r64 true (fun h => by cases h)⟩
  | reg32N =>
    rcases hrole with ⟨rfl, hm, h1, h2⟩; dsimp only [RoleOpMatches] at hm
    rw [h1, h2, hvvvv] at hm
    exact ⟨_, hm, r64, hr, resolveGpr_eq_regName .W32 r64 true (fun h => by cases h)⟩
  | reg64N =>
    rcases hrole with ⟨rfl, hm, h1, h2⟩; dsimp only [RoleOpMatches] at hm
    rw [h1, h2, hvvvv] at hm
    exact ⟨_, hm, r64, hr, resolveGpr_eq_regName .W64 r64 true (fun h => by cases h)⟩
  | orAX =>
    rcases hrole with ⟨rfl, hm, he⟩; dsimp only [RoleOpMatches] at hm
    rw [he] at hm
    exact ⟨_, hm, .rax, hr, resolveGpr_eq_regName w .rax true (fun _ _ => rfl)⟩
  | al =>
    rcases hrole with ⟨rfl, rfl, hm⟩; dsimp only [RoleOpMatches] at hm
    exact ⟨"AL", hm, .rax, hr, rfl⟩
  | _ => cases hrole

public theorem roleOp_regB_matches {env : FieldEnv} {o : XedDecOp} {w : Width} {r : Reg w}
    {r64 : Reg64}
    (hr : r = .low r64 w)
    (hrr : env.get "REXB" = (if regHi1 r64 then 1 else 0))
    (hrm : env.get "RM" = (regLo3 r64).toNat)
    (hrole : RoleOpMatches env (if w == .W8 then .reg8B else .regvB) o)
    (heosz : w ≠ .W8 → env.get "EOSZ" = widthEosz w)
    (hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hidx : env.get "REXB" * 8 + env.get "RM" = reg64Index r64 := by
    rw [hrr, hrm]; exact regHi1_regLo3 r64
  have hrex : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → (env.get "REX" == 1) = true := by
    intro hw hx; simp [hrex8 hw hx]
  cases w
  · dsimp only [RoleOpMatches] at hrole
    rw [hidx] at hrole
    exact ⟨_, hrole, r64, hr, resolveGpr_eq_regName .W8 r64 _ hrex⟩
  all_goals
    dsimp only [RoleOpMatches] at hrole
    rw [hidx, heosz (by decide)] at hrole
    exact ⟨_, hrole, r64, hr, resolveGpr_eq_regName _ r64 _ hrex⟩

public theorem roleOp_regSB_matches {env : FieldEnv} {o : XedDecOp} {w : Width} {r : Reg w}
    {r64 : Reg64}
    (hr : r = .low r64 w)
    (hrr : env.get "REXB" = (if regHi1 r64 then 1 else 0))
    (hsrm : env.get "SRM" = (regLo3 r64).toNat)
    (hrole : RoleOpMatches env (if w == .W8 then .reg8SB else .regvSB) o)
    (heosz : w ≠ .W8 → env.get "EOSZ" = widthEosz w)
    (hrex8 : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → env.get "REX" = 1) :
    ∃ nm, o.reg? = some nm ∧ xedRegMatches r nm := by
  have hidx : env.get "REXB" * 8 + env.get "SRM" = reg64Index r64 := by
    rw [hrr, hsrm]; exact regHi1_regLo3 r64
  have hrex : w = .W8 → (regHi1 r64 || isLow8Rex r64) = true → (env.get "REX" == 1) = true := by
    intro hw hx; simp [hrex8 hw hx]
  cases w
  · dsimp only [RoleOpMatches] at hrole
    rw [hidx] at hrole
    exact ⟨_, hrole, r64, hr, resolveGpr_eq_regName .W8 r64 _ hrex⟩
  all_goals
    dsimp only [RoleOpMatches] at hrole
    rw [hidx, heosz (by decide)] at hrole
    exact ⟨_, hrole, r64, hr, resolveGpr_eq_regName _ r64 _ hrex⟩

public theorem roleOp_mem_matches {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv}
    {o : XedDecOp} {a : AddrExpr} {ma : MemAddr} {reg3 : BitVec 3}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {insLen : Nat}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hmodrm : p.modrm? = some (reg3, .mem ma))
    (hma : resolveMemAddr resRip insLen a = .ok ma)
    (hxb : env.get "REXX" = (if (addrRexXB ma).1 then 1 else 0) ∧
           env.get "REXB" = (if (addrRexXB ma).2 then 1 else 0))
    (hrip : ∀ c d32, a.base = some .rip → a.idx = none → resRip insLen c = .ok d32 →
      match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v)
    (hrole : RoleOpMatches env .mem o)
    (hnz : rolesUseZmm d.roles = false := by decide) :
    ∃ m, o.mem? = some m ∧ xedMemMatches a m pc sz labels := by
  obtain ⟨m, hmEq, hmev⟩ := hrole
  have hmem := hfin.2.2.2.2.1
  rw [hmodrm, hnz] at hmem
  have hexp : evalXedMem env = expectedXedMem ma := hmem hxb.1 hxb.2
  obtain ⟨_, hxm⟩ := resolveMemAddr_spec hma hrip
  exact ⟨m, hmEq, by rw [hmev, hexp]; exact hxm⟩

public theorem mem_matches_of_role_scaled {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} {o : XedDecOp} {reg3 : BitVec 3} {ma : MemAddr} {scale : Nat}
    {resRip : Nat → ConstExpr → Except String (BitVec 32)} {insLen : Nat} {a : AddrExpr}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hfin : FinalEnvAt p d isOne isRel env)
    (hmodrm : p.modrm? = some (reg3, .mem ma))
    (hma : resolveMemAddrScaled scale resRip insLen a = .ok ma)
    (hxb : env.get "REXX" = (if (addrRexXB ma).1 then 1 else 0) ∧
           env.get "REXB" = (if (addrRexXB ma).2 then 1 else 0))
    (hrip : ∀ c d32, a.base = some .rip → a.idx = none → resRip insLen c = .ok d32 →
      match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec (d32.signExtend 64) = labels sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧ d32.signExtend 64 = BitVec.ofInt 64 v)
    (hrole : RoleOpMatches env .mem o)
    (hz : rolesUseZmm d.roles = true := by decide)
    (hscale : descExpectedDispScale d.key.iclass = scale := by decide) :
    ∃ m, o.mem? = some m ∧ xedMemMatches a m pc sz labels := by
  obtain ⟨m, hmEq, hmev⟩ := hrole
  have hmem := hfin.2.2.2.2.1
  rw [hmodrm, hz, hscale] at hmem
  have hexp : evalXedMem env = expectedXedMemScaled scale ma := hmem hxb.1 hxb.2
  obtain ⟨_, hxm⟩ := resolveMemAddrScaled_spec hma hrip
  exact ⟨m, hmEq, by rw [hmev, hexp]; exact hxm⟩

public theorem mem_width_of_evalForm {d : XedFormDesc} {form : XedForm} {env : FieldEnv}
    (hfw : formMemWidthsOk form d = true) {o : XedDecOp} {m : XedMem}
    (ho : o ∈ (evalFormOperands form env).filter (fun o => o.vis != "SUPP"))
    (hm : o.mem? = some m) :
    o.width = descExpectedMemWidth d := by
  simp only [List.mem_filter, evalFormOperands, List.mem_map] at ho
  rcases ho with ⟨⟨op, hop, rfl⟩, hns⟩
  have h1 := List.all_eq_true.mp hfw op hop
  dsimp only at hm hns h1
  have hlhs : (op.lhs == "MEM0" || op.lhs == "AGEN") = true := by
    cases hl : (op.lhs == "MEM0" || op.lhs == "AGEN") with
    | false => rw [hl] at hm; cases hm
    | true => rfl
  simp only [hns, hlhs, Bool.and_true, ↓reduceIte, beq_iff_eq] at h1
  exact h1

@[simp] public theorem ne_adcx_of_not_mem {ic : String}
    (hic : ic ∉ ["LEA", "MOVUPS", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"]) : ic ≠ "ADCX" :=
  fun h => hic (by simp [h])

@[simp] public theorem ne_adox_of_not_mem {ic : String}
    (hic : ic ∉ ["LEA", "MOVUPS", "ADCX", "ADOX", "SHLX", "SARX", "SHRX", "RORX", "MULX",
      "MOVSXD", "MOVSX", "MOVZX"]) : ic ≠ "ADOX" :=
  fun h => hic (by simp [h])

@[expose] public def opRoleIsVec (r : OpRole) : Bool :=
  OpRole.casesOn (motive := fun _ => Bool) r
    (mem := false) (reg8R := false) (reg8B := false) (reg8SB := false)
    (regvR := false) (regvB := false) (regvSB := false)
    (reg16R := false) (reg16B := false)
    (reg32R := false) (reg32B := false) (reg32N := false)
    (reg64R := false) (reg64B := false) (reg64N := false)
    (regzR := false) (regzB := false)
    (xmmR := true) (xmmB := true) (xmmN := true)
    (ymmR := true) (ymmB := true) (ymmN := true)
    (zmmR := true) (zmmB := true) (zmmN := true)
    (ymmB3 := true) (xmmB3 := true) (mask1 := false)
    (orAX := false) (al := false) (cl := false)
    (imm := false) (relbr := false)

@[simp] public theorem opRoleIsVec_nonvec :
    opRoleIsVec .mem = false ∧ opRoleIsVec .imm = false ∧ opRoleIsVec .relbr = false ∧
    opRoleIsVec .reg8R = false ∧ opRoleIsVec .reg8B = false ∧ opRoleIsVec .reg8SB = false ∧
    opRoleIsVec .regvR = false ∧ opRoleIsVec .regvB = false ∧ opRoleIsVec .regvSB = false ∧
    opRoleIsVec .reg16R = false ∧ opRoleIsVec .reg16B = false ∧
    opRoleIsVec .reg32R = false ∧ opRoleIsVec .reg32B = false ∧ opRoleIsVec .reg32N = false ∧
    opRoleIsVec .reg64R = false ∧ opRoleIsVec .reg64B = false ∧ opRoleIsVec .reg64N = false ∧
    opRoleIsVec .regzR = false ∧ opRoleIsVec .regzB = false ∧
    opRoleIsVec .orAX = false ∧ opRoleIsVec .al = false ∧ opRoleIsVec .cl = false := by
  decide

@[simp] public theorem rolesHasVec_nil : rolesHasVec [] = false := rfl

@[simp] public theorem rolesHasVec_cons (r : OpRole) (rs : List OpRole) :
    rolesHasVec (r :: rs) = (opRoleIsVec r || rolesHasVec rs) := by
  cases r <;> rfl

@[simp] public theorem opRoleIsVec_ite (c : Bool) (a b : OpRole) :
    opRoleIsVec (if c then a else b) = (if c then opRoleIsVec a else opRoleIsVec b) := by
  cases c <;> rfl

public theorem prefix_fields_of_final {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} (hfin : FinalEnvAt p d isOne isRel env)
    (hnoAdx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done)))
    (hnoVec66 : (rolesHasVec d.roles && isRefining66Iclass d.key.iclass) = false := by
      try dsimp +zetaDelta
      first
      | rfl
      | decide
      | (simp; done)
      | (simp [*]; done)
      | (repeat' split <;> first | rfl | decide | (simp; done) | (simp [*]; done))) :
    env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0 ∧ env.get "LOCK" = 0 ∧
    (∀ h66 hF3 rex?, p.spine = .legacy h66 hF3 rex? →
      env.get "OSZ" = (if h66 then 1 else 0) ∧ env.get "REP" = (if hF3 then 3 else 0)) ∧
    (∀ r x b m w vvvv pp, p.spine = .vex3 r x b m w vvvv pp →
      env.get "OSZ" = 0 ∧ env.get "REP" = 0) := by
  refine ⟨hfin.1.2.2.1.2.1, hfin.1.2.2.1.2.2, hfin.1.2.2.1.1, ?_, ?_⟩
  · intro h66 hF3 rex? hsp
    have h := hfin.1.2.2.2.2.2.2
    rw [hsp] at h
    exact ⟨by simpa [hnoAdx, hnoVec66] using h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  · intro r x b m w vvvv pp hsp
    have h := hfin.1.2.2.2.2.2.2
    rw [hsp] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2.1⟩

public theorem prefix66_of_final {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} (hfin : FinalEnvAt p d isOne isRel env)
    {hF3 : Bool} {rex? : Option (Bool × Bool × Bool × Bool)}
    (hsp : p.spine = .legacy false hF3 rex?) :
    env.get "PREFIX66" = 0 := by
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  exact h.2.2.2.1.2

public theorem prefix_fields_of_final_adx {p : EncPacket} {d : XedFormDesc} {isOne isRel : Bool}
    {env : FieldEnv} (hfin : FinalEnvAt p d isOne isRel env)
    (hadx : (d.key.iclass == "ADCX" || d.key.iclass == "ADOX") = true) :
    env.get "ASZ" = 0 ∧ env.get "SEG_OVD" = 0 ∧ env.get "LOCK" = 0 ∧
    (∀ h66 hF3 rex?, p.spine = .legacy h66 hF3 rex? →
      env.get "OSZ" = 0 ∧ env.get "PREFIX66" = (if h66 then 1 else 0) ∧
      env.get "REP" = (if hF3 then 3 else 0)) := by
  refine ⟨hfin.1.2.2.1.2.1, hfin.1.2.2.1.2.2, hfin.1.2.2.1.1, ?_⟩
  intro h66 hF3 rex? hsp
  have h := hfin.1.2.2.2.2.2.2
  rw [hsp] at h
  exact ⟨by simpa [hadx] using h.2.2.2.2.1, h.2.2.2.1.2, h.2.2.2.2.2.1⟩

public theorem xedMemWidthMatches_of_eosz {w : Width} {o : XedDecOp} {env : FieldEnv}
    (hw : o.width = (if w == .W8 then "b" else "v"))
    (he : w ≠ .W8 → env.get "EOSZ" = widthEosz w) :
    xedMemWidthMatches w o env := by
  cases w
  · exact hw
  · exact ⟨hw, he (by decide)⟩
  · exact ⟨hw, he (by decide)⟩
  · exact ⟨hw, he (by decide)⟩

end LeanQbe.T.Amd64.AsmV2
