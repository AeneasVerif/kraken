module

public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.AsmV2.RuleTableData

/-!
# x86-64 Byte-Fetching Decoder & XED Prefix Matching
(`LeanQbe.T.Amd64.Native.ByteSemDecode`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
constructive x86-64 XED decoder grounded in the `292` verbatim Intel XED blocks (`XedSubsetText` /
`XedDecodes`), together with kernel `decide` coverage (`chunkCov0..17`), pairwise rule
disjointness (`chunkDisj0..17`), and the pattern/prefix invariant `matchPatToks_scanPatToks_prefix`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Kraken
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2

/-! ## 1. XED Prefix Matching & Complete Coverage of `xedSubsetBlocks` -/

/-- Check whether `bytes` matches `opcodes` starting at byte offset `off`. -/
@[expose] public def bytesMatchOpcodes (bytes : ByteArray) (off : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    match readByteAt? bytes off with
    | some b' => (b == b') && bytesMatchOpcodes bytes (off + 1) rest
    | none => false

/-- Legacy iclasses whose XED pattern carries `REP = 0` (`osz_refining_prefix`) and shares an
opcode byte with an `f3_refining_prefix` (`REP = 3`) instruction (`ADCX`/`ADOX`, `MOVDQA`/
`MOVDQU`). -/
@[expose] public def iclassRequiresRep0 (ic : String) : Bool :=
  ic == "ADCX" || ic == "MOVDQA"

/-- Check whether `XedFormDesc` matches the deterministic spine `(isVex, mp, env₁)` and
opcode/ModRM/SRM prefix bytes at `off₀`. -/
@[expose] public def descMatchesPrefix (d : XedFormDesc) (isVex : Bool) (mp : Nat)
    (env₁ : FieldEnv) (bytes : ByteArray) (off₀ : Nat) : Bool :=
  (d.key.isVex == isVex) &&
  (d.mapNo == mp) &&
  d.key.req66?.all (· == (env₁.get "OSZ" == 1)) &&
  (!d.key.reqF3 || env₁.get "REP" == 3) &&
  (if iclassRequiresRep0 d.key.iclass then env₁.get "REP" == 0 else true) &&
  d.key.reqRexW?.all (· == (env₁.get "REXW" == 1)) &&
  (if d.key.isVex then d.key.vexPp == env₁.get "VEX_PREFIX" else true) &&
  (if d.key.isVex then env₁.get "VL" == (if rolesUseYmm d.roles then 1 else 0) else true) &&
  (if d.reqNovsr then env₁.get "VEXDEST3" == 1 && env₁.get "VEXDEST210" == 7 else true) &&
  bytesMatchOpcodes bytes off₀ d.key.opcodes &&
  (match d.key.srmBase? with
   | none => true
   | some base =>
     match readByteAt? bytes (off₀ + d.key.opcodes.length) with
     | some b => decide (base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8)
     | none => false) &&
  (match d.key.modIs3?, d.key.regFixed? with
   | none, none => true
   | m?, r? =>
     match readByteAt? bytes (off₀ + d.key.opcodes.length) with
     | some b =>
       m?.all (· == (b.toNat / 64 == 3)) && r?.all (· == ((b.toNat / 8) % 8))
     | none => false)

/-- Constructive XED decoder over all `409` 64-bit forms of `xedSubsetBlocks`. -/
@[expose] public def decodeXed? (bytes : ByteArray) : Option XedDecodedInst :=
  match evalSpinePrefix bytes with
  | none => none
  | some (sp, mp, env₁, off₀) =>
    let isVex := match sp with | .vex => true | .legacy => false
    match allRuleEntries.find? (fun e => descMatchesPrefix e.desc isVex mp env₁ bytes off₀) with
    | none => none
    | some e => decodeWithForm (entryBlkIdx e) e.formIdx bytes

public theorem decodeXed?_sound {bytes : ByteArray} {x : XedDecodedInst}
    (h : decodeXed? bytes = some x) : XedDecodes bytes x := by
  unfold decodeXed? at h
  cases hs : evalSpinePrefix bytes with
  | none => rw [hs] at h; cases h
  | some r =>
    rw [hs] at h
    rcases r with ⟨sp, mp, env₁, off₀⟩
    dsimp only at h
    cases hf : allRuleEntries.find?
        (fun e => descMatchesPrefix e.desc (match sp with | .vex => true | .legacy => false)
          mp env₁ bytes off₀) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      exact decodeWithForm_sound h

/-- True iff `form` carries a guard `MODE != 2` or `REX2 = 1` impossible after `evalSpinePrefix`. -/
@[expose] public def formIsNon64OrRex2 (form : XedForm) : Bool :=
  form.pattern.any fun
    | .guard "MODE" .neq 2 => true
    | .guard "REX2" .eq 1 => true
    | _ => false

/-- True iff `toks` contains no `OSZ` guard. -/
@[expose] public def noOszGuard (toks : List XedPatTok) : Bool :=
  toks.all fun
    | .guard "OSZ" _ _ => false
    | _ => true

/-- True iff no `OSZ` guard appears after `FORCE64()`, `IMMUNE66()`, `IMMUNE66_LOOP64()`,
`REFINING66()`, or `IGNORE66()`. -/
@[expose] public def noOszAfterReset : List XedPatTok → Bool
  | [] => true
  | .nt nm :: rest =>
    if nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66" then
      noOszGuard rest
    else
      noOszAfterReset rest
  | _ :: rest => noOszAfterReset rest

/-- True iff `form.pattern` never modifies `MODE`, `REX2`, `OSZ`, `REP`, `REXW`, `VEX_PREFIX`,
`VL`, `VEXDEST3`, `VEXDEST210` and never guards `OSZ` after `FORCE64`/`IMMUNE66`/`REFINING66`/
`IGNORE66`. -/
@[expose] public def formPrefixSafe (form : XedForm) : Bool :=
  form.pattern.all (fun
    | .capture fld _ =>
      fld != "MODE" && fld != "REX2" && fld != "OSZ" && fld != "REP" &&
      fld != "REXW" && fld != "VEX_PREFIX" && fld != "VL" &&
      fld != "VEXDEST3" && fld != "VEXDEST210"
    | _ => true) &&
  noOszAfterReset form.pattern

@[expose] public def checkFormCovered (ci : Nat) (chunkRules : List XedRuleEntry) (bi fi : Nat)
    (form : XedForm) : Bool :=
  formPrefixSafe form &&
  (formIsNon64OrRex2 form ||
    match extractFormDesc form with
    | none => false
    | some d =>
      (if d.key.isVex then
        match scanPatToks {} form.pattern with
        | some st => st.seenVexPp
        | none => false
       else true) &&
      (if iclassRequiresRep0 d.key.iclass then
        match scanPatToks {} form.pattern with
        | some st => st.seenRep0
        | none => false
       else true) &&
      (if d.reqNovsr then
        (form.pattern.any fun | .guard "VEXDEST3" .eq 1 => true | _ => false) &&
        (form.pattern.any fun | .guard "VEXDEST210" .eq 7 => true | _ => false)
       else true) &&
      chunkRules.any (fun e => e.chunkIdx == ci && e.blkInChunk == bi &&
        e.formIdx == fi && eqFormDesc e.desc d))

@[expose] public def checkChunkCovered (ci : Nat) (chunk : List (String × List String))
    (chunkRules : List XedRuleEntry) : Bool :=
  (List.range chunk.length).all fun bi =>
    match chunk[bi]? with
    | none => false
    | some (_, lines) =>
      match lines with
      | [] => false
      | a :: rest =>
        rawBlockNoNewline (a :: rest) &&
        match parseXedLinesAux "" "" none none [] ((a :: rest).map (·.toByteArray.data.toList)) with
        | .error _ => false
        | .ok forms =>
          (List.range forms.length).all fun fi =>
            match forms[fi]? with
            | none => false
            | some form => checkFormCovered ci chunkRules bi fi form

public theorem chunkCov0 :
    checkChunkCovered 0 (xedSubsetRawChunks[0]'(by decide)) ruleChunk0 = true := by decide
public theorem chunkCov1 :
    checkChunkCovered 1 (xedSubsetRawChunks[1]'(by decide)) ruleChunk1 = true := by decide
public theorem chunkCov2 :
    checkChunkCovered 2 (xedSubsetRawChunks[2]'(by decide)) ruleChunk2 = true := by decide
public theorem chunkCov3 :
    checkChunkCovered 3 (xedSubsetRawChunks[3]'(by decide)) ruleChunk3 = true := by decide
public theorem chunkCov4 :
    checkChunkCovered 4 (xedSubsetRawChunks[4]'(by decide)) ruleChunk4 = true := by decide
public theorem chunkCov5 :
    checkChunkCovered 5 (xedSubsetRawChunks[5]'(by decide)) ruleChunk5 = true := by decide
public theorem chunkCov6 :
    checkChunkCovered 6 (xedSubsetRawChunks[6]'(by decide)) ruleChunk6 = true := by decide
public theorem chunkCov7 :
    checkChunkCovered 7 (xedSubsetRawChunks[7]'(by decide)) ruleChunk7 = true := by decide
public theorem chunkCov8 :
    checkChunkCovered 8 (xedSubsetRawChunks[8]'(by decide)) ruleChunk8 = true := by decide
public theorem chunkCov9 :
    checkChunkCovered 9 (xedSubsetRawChunks[9]'(by decide)) ruleChunk9 = true := by decide
public theorem chunkCov10 :
    checkChunkCovered 10 (xedSubsetRawChunks[10]'(by decide)) ruleChunk10 = true := by decide
public theorem chunkCov11 :
    checkChunkCovered 11 (xedSubsetRawChunks[11]'(by decide)) ruleChunk11 = true := by decide
public theorem chunkCov12 :
    checkChunkCovered 12 (xedSubsetRawChunks[12]'(by decide)) ruleChunk12 = true := by decide
public theorem chunkCov13 :
    checkChunkCovered 13 (xedSubsetRawChunks[13]'(by decide))
      (ruleChunk13 ++ ruleChunkVecSse) = true := by decide
public theorem chunkCov14 :
    checkChunkCovered 14 (xedSubsetRawChunks[14]'(by decide)) ruleChunk14 = true := by decide
public theorem chunkCov15 :
    checkChunkCovered 15 (xedSubsetRawChunks[15]'(by decide)) ruleChunk15 = true := by decide
public theorem chunkCov16 :
    checkChunkCovered 16 (xedSubsetRawChunks[16]'(by decide)) ruleChunk16 = true := by decide
public theorem chunkCov17 :
    checkChunkCovered 17 (xedSubsetRawChunks[17]'(by decide))
      (ruleChunk17 ++ ruleChunkVecAvx) = true := by decide

/-! ## 3. Pairwise Disjointness of All `409` XED Rules -/

@[expose] public def optCompat {α : Type} [BEq α] : Option α → Option α → Bool
  | some a, some b => a == b
  | _, _ => true

@[expose] public def opcodesCompat (ops1 : List UInt8) (srm1 : Option UInt8)
    (ops2 : List UInt8) (srm2 : Option UInt8) : Bool :=
  match ops1, ops2 with
  | b1 :: r1, b2 :: r2 => b1 == b2 && opcodesCompat r1 srm1 r2 srm2
  | [], [] =>
    match srm1, srm2 with
    | some base1, some base2 =>
      decide (base1.toNat < base2.toNat + 8 ∧ base2.toNat < base1.toNat + 8)
    | _, _ => true
  | [], b2 :: _ =>
    match srm1 with
    | some base1 => decide (base1.toNat ≤ b2.toNat ∧ b2.toNat < base1.toNat + 8)
    | none => true
  | b1 :: _, [] =>
    match srm2 with
    | some base2 => decide (base2.toNat ≤ b1.toNat ∧ b1.toNat < base2.toNat + 8)
    | none => true

@[expose] public def descsCompat (d₁ d₂ : XedFormDesc) : Bool :=
  (d₁.key.isVex == d₂.key.isVex) &&
  (d₁.mapNo == d₂.mapNo) &&
  optCompat d₁.key.req66? d₂.key.req66? &&
  (if (d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
      (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass) then false else true) &&
  optCompat d₁.key.reqRexW? d₂.key.reqRexW? &&
  (!d₁.key.isVex || d₁.key.vexPp == d₂.key.vexPp) &&
  (!d₁.key.isVex || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) &&
  opcodesCompat d₁.key.opcodes d₁.key.srmBase? d₂.key.opcodes d₂.key.srmBase? &&
  (if d₁.key.opcodes.length == d₂.key.opcodes.length &&
      d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone then
    optCompat d₁.key.modIs3? d₂.key.modIs3? &&
    optCompat d₁.key.regFixed? d₂.key.regFixed?
  else true)

@[expose] public def entryIdEq (e₁ e₂ : XedRuleEntry) : Bool :=
  e₁.chunkIdx == e₂.chunkIdx && e₁.blkInChunk == e₂.blkInChunk && e₁.formIdx == e₂.formIdx

@[expose] public def chunkDisjointChunk (c₁ c₂ : List XedRuleEntry) : Bool :=
  c₁.all fun e₁ =>
    c₂.all fun e₂ =>
      entryIdEq e₁ e₂ || !descsCompat e₁.desc e₂.desc

@[expose] public def chunkDisjointAll (chunk : List XedRuleEntry) : Bool :=
  ruleChunksList.all fun c₂ => chunkDisjointChunk chunk c₂

public theorem chunkDisj0 : chunkDisjointAll ruleChunk0 = true := by decide
public theorem chunkDisj1 : chunkDisjointAll ruleChunk1 = true := by decide
public theorem chunkDisj2 : chunkDisjointAll ruleChunk2 = true := by decide
public theorem chunkDisj3 : chunkDisjointAll ruleChunk3 = true := by decide
public theorem chunkDisj4 : chunkDisjointAll ruleChunk4 = true := by decide
public theorem chunkDisj5 : chunkDisjointAll ruleChunk5 = true := by decide
public theorem chunkDisj6 : chunkDisjointAll ruleChunk6 = true := by decide
public theorem chunkDisj7 : chunkDisjointAll ruleChunk7 = true := by decide
public theorem chunkDisj8 : chunkDisjointAll ruleChunk8 = true := by decide
public theorem chunkDisj9 : chunkDisjointAll ruleChunk9 = true := by decide
public theorem chunkDisj10 : chunkDisjointAll ruleChunk10 = true := by decide
public theorem chunkDisj11 : chunkDisjointAll ruleChunk11 = true := by decide
public theorem chunkDisj12 : chunkDisjointAll ruleChunk12 = true := by decide
public theorem chunkDisj13 : chunkDisjointAll ruleChunk13 = true := by decide
public theorem chunkDisj14 : chunkDisjointAll ruleChunk14 = true := by decide
public theorem chunkDisj15 : chunkDisjointAll ruleChunk15 = true := by decide
public theorem chunkDisj16 : chunkDisjointAll ruleChunk16 = true := by decide
public theorem chunkDisj17 : chunkDisjointAll ruleChunk17 = true := by decide
public theorem chunkDisjVecSse : chunkDisjointAll ruleChunkVecSse = true := by decide
public theorem chunkDisjVecAvx : chunkDisjointAll ruleChunkVecAvx = true := by decide

/-! ## 4. Completeness of `decodeXed?` & `xedDecodes_deterministic` -/

private theorem resetRex_preserves (env : FieldEnv) {k : String}
    (hk : k ∉ ["REX", "REXW", "REXR", "REXX", "REXB"]) :
    (resetRex env).get k = env.get k := by
  unfold resetRex
  split
  · rfl
  · repeat rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]

private theorem scanLegacyPrefixes_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (fuel : Nat) {k : String}
    (hk : k ∉ ["OSZ", "PREFIX66", "ASZ", "LOCK", "REP", "SEG_OVD", "HINT",
      "REX", "REXW", "REXR", "REXX", "REXB"]) :
    (scanLegacyPrefixes bytes off env fuel).1.get k = env.get k := by
  induction fuel generalizing off env with
  | zero => rfl
  | succ f ih =>
    unfold scanLegacyPrefixes
    cases readByteAt? bytes off with
    | none => rfl
    | some b =>
      dsimp only
      cases hs : stepLegacyPrefix env b with
      | none => rfl
      | some env' =>
        rw [ih _ _]
        have hkr : k ∉ ["REX", "REXW", "REXR", "REXX", "REXB"] :=
          fun hm => hk (by rcases List.mem_cons.mp hm with rfl | hm <;> simp_all)
        unfold stepLegacyPrefix at hs; dsimp only at hs
        split at hs <;> (try split at hs) <;> cases hs
        all_goals
          repeat rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]
          try exact resetRex_preserves env hkr

private theorem setLong64Sizes_get_ne (env : FieldEnv) {k : String}
    (hk : k ∉ ["EASZ", "EOSZ", "SMODE"]) :
    (setLong64Sizes env).get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold setLong64Sizes; simp [FieldEnv.get_set_ne, hk]

public theorem evalSpinePrefix_mode_rex2 {bytes : ByteArray} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ : FieldEnv} (h : evalSpinePrefix bytes = some (sp, mp, env₁, off₀)) :
    env₁.get "MODE" = 2 ∧ env₁.get "REX2" = 0 := by
  unfold evalSpinePrefix at h
  dsimp only at h
  cases hb : readByteAt? bytes (scanLegacyPrefixes bytes 0
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14).2 with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h; dsimp only at h
    have hscanM : (scanLegacyPrefixes bytes 0
        (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14).1.get "MODE" = 2 := by
      rw [scanLegacyPrefixes_preserves _ _ _ _ (by decide)]
      simp [FieldEnv.get_set_ne, FieldEnv.get_set_eq]
    have hscanR : (scanLegacyPrefixes bytes 0
        (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14).1.get "REX2" = 0 := by
      rw [scanLegacyPrefixes_preserves _ _ _ _ (by decide)]
      simp [FieldEnv.get_set_ne, FieldEnv.get_empty]
    split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, _, rfl, _⟩
        refine ⟨?_, ?_⟩ <;> (
          unfold decodeVex3; rw [setLong64Sizes_get_ne _ (by decide)]
          simp [FieldEnv.get_set_ne, hscanM, hscanR])
      · cases h
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl, _⟩
          refine ⟨?_, ?_⟩ <;> (
            unfold decodeVex2 decodeVex3; rw [setLong64Sizes_get_ne _ (by decide)]
            simp [FieldEnv.get_set_ne, hscanM, hscanR])
        · cases h
      · split at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, _, rfl, _⟩
          refine ⟨?_, ?_⟩ <;> (
            rw [setLong64Sizes_get_ne _ (by decide)]
            simp [FieldEnv.get_set_ne, hscanM, hscanR])

private theorem evalModrmTail_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"])
    (h : evalModrmTail bytes off env = some (env', off')) :
    env'.get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold evalModrmTail at h; dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · next env1 off1 nd hsib =>
      have he1 : env1.get k = env.get k := by
        split at hsib
        · split at hsib <;> cases hsib; simp [FieldEnv.get_set_ne, hk]
        · cases hsib; rfl
      split at h
      · split at h <;> cases h; simp [FieldEnv.get_set_ne, hk, he1]
      · split at h
        · split at h <;> cases h; simp [FieldEnv.get_set_ne, hk, he1]
        · cases h; exact he1

public theorem evalPatternNt_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"])
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get k = env.get k := by
  unfold evalPatternNt at h
  dsimp only at h
  split at h
  · exact evalModrmTail_preserves bytes off env
      (fun hm => hk (by rcases List.mem_cons.mp hm with rfl | hm <;> simp_all)) h
  all_goals
    first
    | (cases h; done)
    | (cases h; rfl; done)
    | (cases h; exact FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)) _; done)
    | (cases h; rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)),
        FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]; done)
    | (split at h <;> cases h
       rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)),
         FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]; done)
    | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hv⟩; cases hv
       rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide)),
         FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]; done)

private theorem evalPatternNt_preserves_osz (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat}
    (hnm : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66") = false)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get "OSZ" = env.get "OSZ" := by
  unfold evalPatternNt at h
  dsimp only at h
  split at h
  · exact evalModrmTail_preserves bytes off env (by decide) h
  all_goals
    first
    | (simp at hnm; done)
    | (cases h; done)
    | (cases h; rfl; done)
    | (cases h; exact FieldEnv.get_set_ne _ (by decide) _; done)
    | (cases h; rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; done)
    | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨_, _, hv⟩; cases hv
       rw [FieldEnv.get_set_ne _ (by decide), FieldEnv.get_set_ne _ (by decide)]; done)

private theorem matchPatToks_preserves (bytes : ByteArray) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"]) :
    ∀ (toks : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      (∀ t ∈ toks, match t with | .capture fld _ => fld ≠ k | _ => true) →
      matchPatToks bytes toks env off buf = some (env', off') →
      env'.get k = env.get k
  | [], env, off, buf, env', off', _, h => by
    simp only [matchPatToks] at h
    split at h
    · cases h; rfl
    · cases h
  | tok :: rest, env, off, buf, env', off', hsafe, h => by
    have ht := hsafe tok List.mem_cons_self
    have hr : ∀ t ∈ rest, match t with | .capture fld _ => fld ≠ k | _ => true :=
      fun t hm => hsafe t (List.mem_cons_of_mem _ hm)
    cases tok with
    | bits bs =>
      simp only [matchPatToks] at h
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some _ => rw [hm] at h; exact matchPatToks_preserves bytes hk rest env r1.2.1 r1.2.2 hr h
    | capture fld bs =>
      simp only [matchPatToks] at h
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h
          have ih := matchPatToks_preserves bytes hk rest (env.set fld v) r1.2.1 r1.2.2 hr h
          have hne : k ≠ fld := fun he => ht he.symm
          exact ih.trans (FieldEnv.get_set_ne env hne v)
    | guard fld op v =>
      simp only [matchPatToks] at h
      split at h
      · exact matchPatToks_preserves bytes hk rest env off buf hr h
      · cases h
    | nt nm =>
      simp only [matchPatToks] at h
      split at h
      · cases h
      · cases he : evalPatternNt bytes off env nm with
        | none => simp [he] at h
        | some r1 =>
          simp only [he] at h
          exact (matchPatToks_preserves bytes hk rest r1.1 r1.2 [] hr h).trans
            (evalPatternNt_preserves bytes off env nm hk he)

public theorem formPrefixSafe_no_cap (form : XedForm) (hsafe : formPrefixSafe form = true)
    {k : String}
    (hk : k ∈ ["MODE", "REX2", "OSZ", "REP", "REXW", "VEX_PREFIX", "VL",
      "VEXDEST3", "VEXDEST210"]) :
    ∀ t ∈ form.pattern, match t with | .capture fld _ => fld ≠ k | _ => true := by
  intro t hm
  have hsafe1 := (Bool.and_eq_true _ _ |>.mp hsafe).1
  have ht := List.all_eq_true.mp hsafe1 t hm
  cases t with
  | capture fld _ =>
    intro heq; subst heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht
  | bits _ | guard _ _ _ | nt _ => trivial

public theorem formPrefixSafe_noOszAfterReset (form : XedForm)
    (hsafe : formPrefixSafe form = true) :
    noOszAfterReset form.pattern = true :=
  (Bool.and_eq_true _ _ |>.mp hsafe).2

private theorem noOszGuard_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : noOszGuard (t :: rest) = true) : noOszGuard rest = true :=
  (Bool.and_eq_true _ _ |>.mp h).2

private theorem noOszAfterReset_of_noOszGuard :
    ∀ (ts : List XedPatTok), noOszGuard ts = true → noOszAfterReset ts = true
  | [], _ => rfl
  | t :: rest, h => by
    have hr := noOszGuard_tail h
    cases t with
    | nt nm =>
      unfold noOszAfterReset
      split
      · exact hr
      · exact noOszAfterReset_of_noOszGuard rest hr
    | bits _ | capture _ _ | guard _ _ _ =>
      exact noOszAfterReset_of_noOszGuard rest hr

private theorem noOszAfterReset_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : noOszAfterReset (t :: rest) = true) : noOszAfterReset rest = true := by
  cases t with
  | nt nm =>
    unfold noOszAfterReset at h
    split at h
    · exact noOszAfterReset_of_noOszGuard rest h
    · exact h
  | bits _ | capture _ _ | guard _ _ _ => exact h

@[expose] public def safePrefixToks (toks : List XedPatTok) : Prop :=
  (∀ t ∈ toks, match t with
    | .capture fld _ => fld ∉ ["MODE", "REX2", "OSZ", "REP", "REXW",
        "VEX_PREFIX", "VL", "VEXDEST3", "VEXDEST210"]
    | _ => true) ∧
  noOszAfterReset toks = true

private theorem safePrefixToks_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : safePrefixToks (t :: rest)) : safePrefixToks rest :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), noOszAfterReset_tail h.2⟩

@[expose] public def envPrefixOk (env₁ env : FieldEnv) (toks : List XedPatTok) : Prop :=
  (∀ fld ∈ ["REP", "REXW", "VEX_PREFIX", "VL", "VEXDEST3", "VEXDEST210"],
    env.get fld = env₁.get fld) ∧
  (noOszGuard toks = true ∨ env.get "OSZ" = env₁.get "OSZ")

private theorem envPrefixOk_tail {env₁ env : FieldEnv} {t : XedPatTok} {rest : List XedPatTok}
    (h : envPrefixOk env₁ env (t :: rest)) : envPrefixOk env₁ env rest :=
  ⟨h.1, h.2.elim (fun hg => Or.inl (noOszGuard_tail hg)) Or.inr⟩

private theorem envPrefixOk_set_ne {env₁ env : FieldEnv} {toks : List XedPatTok}
    {fld : String} {v : Nat}
    (hne : fld ∉ ["OSZ", "REP", "REXW", "VEX_PREFIX", "VL", "VEXDEST3", "VEXDEST210"])
    (h : envPrefixOk env₁ env toks) : envPrefixOk env₁ (env.set fld v) toks := by
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk' : k ≠ fld := fun he => by
      subst he; exact hne (List.mem_cons_of_mem _ hk)
    exact (FieldEnv.get_set_ne env hk' v).trans (h.1 k hk)
  · rcases h.2 with hg | ho
    · exact Or.inl hg
    · have ho' : ("OSZ" : String) ≠ fld := fun he => hne (he ▸ List.mem_cons_self)
      exact Or.inr ((FieldEnv.get_set_ne env ho' v).trans ho)

@[expose] public def tokIsNon64OrRex2 : XedPatTok → Bool
  | .guard "MODE" .neq 2 => true
  | .guard "REX2" .eq 1 => true
  | _ => false

public theorem matchPatToks_non64_false (bytes : ByteArray) :
    ∀ (toks : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool),
      (∀ t ∈ toks, match t with
        | .capture fld _ => fld ≠ "MODE" ∧ fld ≠ "REX2"
        | _ => true) →
      env.get "MODE" = 2 →
      env.get "REX2" = 0 →
      toks.any tokIsNon64OrRex2 = true →
      matchPatToks bytes toks env off buf = none
  | [], _, _, _, _, _, _, hany => by simp at hany
  | tok :: rest, env, off, buf, hsafe, hmode, hrex2, hany => by
    have hsafeR : ∀ t ∈ rest, match t with
        | .capture fld _ => fld ≠ "MODE" ∧ fld ≠ "REX2"
        | _ => true := fun t hm => hsafe t (List.mem_cons_of_mem _ hm)
    simp only [List.any_cons, Bool.or_eq_true] at hany
    cases tok with
    | bits bs =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      simp only [matchPatToks]
      cases takeBits bytes off buf bs.length with
      | none => rfl
      | some r1 =>
        dsimp only
        cases matchBitVals bs r1.1 with
        | none => rfl
        | some _ =>
          exact matchPatToks_non64_false bytes rest env r1.2.1 r1.2.2 hsafeR hmode hrex2 hanyR
    | capture fld bs =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      have hne := hsafe (.capture fld bs) List.mem_cons_self
      simp only at hne
      simp only [matchPatToks]
      cases takeBits bytes off buf bs.length with
      | none => rfl
      | some r1 =>
        dsimp only
        cases matchBitVals bs r1.1 with
        | none => rfl
        | some v =>
          exact matchPatToks_non64_false bytes rest (env.set fld v) r1.2.1 r1.2.2 hsafeR
            (by rw [FieldEnv.get_set_ne env hne.1.symm]; exact hmode)
            (by rw [FieldEnv.get_set_ne env hne.2.symm]; exact hrex2) hanyR
    | guard fld op v =>
      simp only [matchPatToks]
      by_cases hbad : ((fld == "MODE" && op == .neq && v == 2) ||
          (fld == "REX2" && op == .eq && v == 1)) = true
      · have hgF : evalGuard env fld op v = false := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
          rcases hbad with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
          · simp [evalGuard, hmode]
          · simp [evalGuard, hrex2]
        simp [hgF]
      · have hnot : tokIsNon64OrRex2 (.guard fld op v) = false := by
          cases htok : tokIsNon64OrRex2 (.guard fld op v) with
          | false => rfl
          | true =>
            exfalso; apply hbad
            cases op <;> unfold tokIsNon64OrRex2 at htok <;> split at htok <;>
              cases htok <;> simp_all
        rw [hnot] at hany
        have hanyR : rest.any tokIsNon64OrRex2 = true := by
          rcases hany with h | hr; · cases h
          exact hr
        split
        · exact matchPatToks_non64_false bytes rest env off buf hsafeR hmode hrex2 hanyR
        · rfl
    | nt nm =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      simp only [matchPatToks]
      split
      · rfl
      · cases he : evalPatternNt bytes off env nm with
        | none => rfl
        | some r1 =>
          exact matchPatToks_non64_false bytes rest r1.1 r1.2 [] hsafeR
            (by rw [evalPatternNt_preserves bytes off env nm (by decide) he]; exact hmode)
            (by rw [evalPatternNt_preserves bytes off env nm (by decide) he]; exact hrex2)
            hanyR

private theorem takeBits_buf_le (bytes : ByteArray) (off : Nat) (n : Nat) :
    ∀ buf : List Bool, n ≤ buf.length →
      takeBits bytes off buf n = some (buf.take n, off, buf.drop n)
  | buf, hle => by
    induction n generalizing buf with
    | zero => simp [takeBits]
    | succ k ih =>
      cases buf with
      | nil => simp at hle
      | cons b rest =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hle
        simp only [takeBits, ih rest hle, List.take_succ_cons, List.drop_succ_cons]

private theorem takeBits_empty_pos (bytes : ByteArray) (off : Nat) {n : Nat}
    (h1 : 0 < n) (h8 : n ≤ 8) :
    takeBits bytes off [] n =
      match readByteAt? bytes off with
      | none => none
      | some byte => some ((byteBitsMSB byte).take n, off + 1, (byteBitsMSB byte).drop n) := by
  cases n with
  | zero => omega
  | succ k =>
    unfold takeBits
    cases hb : readByteAt? bytes off with
    | none => rfl
    | some byte =>
      dsimp only [byteBitsMSB]
      have hk7 : k ≤ [((byte.toNat / 64) % 2 == 1), ((byte.toNat / 32) % 2 == 1),
          ((byte.toNat / 16) % 2 == 1), ((byte.toNat / 8) % 2 == 1),
          ((byte.toNat / 4) % 2 == 1), ((byte.toNat / 2) % 2 == 1),
          (byte.toNat % 2 == 1)].length := by simp; omega
      rw [takeBits_buf_le bytes (off + 1) k _ hk7]
      simp

private def foldBitsBool (l : List Bool) : Nat :=
  l.foldl (fun a bit => a * 2 + if bit then 1 else 0) 0

private theorem byteBitsMSB_folds_aux :
    (List.range 16).all (fun hi => (List.range 16).all (fun lo =>
      (foldBitsBool (byteBitsMSB (UInt8.ofNat (hi * 16 + lo))) == hi * 16 + lo) &&
      (foldBitsBool ((byteBitsMSB (UInt8.ofNat (hi * 16 + lo))).take 5) == (hi * 16 + lo) / 8) &&
      (foldBitsBool ((byteBitsMSB (UInt8.ofNat (hi * 16 + lo))).take 2) == (hi * 16 + lo) / 64) &&
      (foldBitsBool (((byteBitsMSB (UInt8.ofNat (hi * 16 + lo))).drop 2).take 3) ==
        ((hi * 16 + lo) / 8) % 8))) = true := by
  decide

private theorem byteBitsMSB_folds_mem (b : UInt8) :
    (foldBitsBool (byteBitsMSB b) = b.toNat) ∧
    (foldBitsBool ((byteBitsMSB b).take 5) = b.toNat / 8) ∧
    (foldBitsBool ((byteBitsMSB b).take 2) = b.toNat / 64) ∧
    (foldBitsBool (((byteBitsMSB b).drop 2).take 3) = (b.toNat / 8) % 8) := by
  have hlt := b.toNat_lt
  have hhi : b.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hlo : b.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp byteBitsMSB_folds_aux (b.toNat / 16) hhi
  have h2 := List.all_eq_true.mp h1 (b.toNat % 16) hlo
  have hmul : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  have hbyte : UInt8.ofNat b.toNat = b := by
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    simp
  rw [hmul, hbyte] at h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

private theorem foldl_byteBitsMSB_eq (b : UInt8) :
    (byteBitsMSB b).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = b.toNat :=
  (byteBitsMSB_folds_mem b).1

private theorem matchBitVals_go_eq_foldl :
    ∀ (pat : List XedBitVal) (bits : List Bool) (acc v : Nat),
      pat.length = bits.length →
      matchBitVals.go acc pat bits = some v →
      v = bits.foldl (fun a bit => a * 2 + if bit then 1 else 0) acc
  | [], [], _, _, _, h => by simp [matchBitVals.go] at h; exact h.symm
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
  | .b0 :: ps, false :: bs, acc, v, hl, h => by
    simp only [matchBitVals.go] at h
    simpa [List.foldl_cons] using
      matchBitVals_go_eq_foldl ps bs (acc * 2) v (by simpa using hl) h
  | .b0 :: _, true :: _, _, _, _, h => by simp [matchBitVals.go] at h
  | .b1 :: _, false :: _, _, _, _, h => by simp [matchBitVals.go] at h
  | .b1 :: ps, true :: bs, acc, v, hl, h => by
    simp only [matchBitVals.go] at h
    simpa [List.foldl_cons] using
      matchBitVals_go_eq_foldl ps bs (acc * 2 + 1) v (by simpa using hl) h
  | .wild :: ps, b :: bs, acc, v, hl, h => by
    simp only [matchBitVals.go] at h
    simpa [List.foldl_cons] using
      matchBitVals_go_eq_foldl ps bs (acc * 2 + if b then 1 else 0) v (by simpa using hl) h

private theorem matchBitVals_go_bitsToNatAux_eq :
    ∀ (pat : List XedBitVal) (bits : List Bool) (acc k v : Nat),
      bitsToNatAux acc pat = some k →
      matchBitVals.go acc pat bits = some v →
      bits = pat.map (fun | .b1 => true | _ => false) ∧ v = k
  | [], [], _, _, _, hk, hv => by
    simp [bitsToNatAux] at hk; simp [matchBitVals.go] at hv; exact ⟨rfl, hv.symm.trans hk⟩
  | [], _ :: _, _, _, _, _, hv | _ :: _, [], _, _, _, _, hv => by
    simp [matchBitVals.go] at hv
  | .b0 :: ps, false :: bs, acc, k, v, hk, hv => by
    simp only [bitsToNatAux] at hk; simp only [matchBitVals.go] at hv
    obtain ⟨hb, he⟩ := matchBitVals_go_bitsToNatAux_eq ps bs (acc * 2) k v hk hv
    exact ⟨by simp [hb], he⟩
  | .b0 :: _, true :: _, _, _, _, _, hv => by simp [matchBitVals.go] at hv
  | .b1 :: _, false :: _, _, _, _, _, hv => by simp [matchBitVals.go] at hv
  | .b1 :: ps, true :: bs, acc, k, v, hk, hv => by
    simp only [bitsToNatAux] at hk; simp only [matchBitVals.go] at hv
    obtain ⟨hb, he⟩ := matchBitVals_go_bitsToNatAux_eq ps bs (acc * 2 + 1) k v hk hv
    exact ⟨by simp [hb], he⟩
  | .wild :: _, _, _, _, _, hk, _ => by simp [bitsToNatAux] at hk

private theorem matchBitVals_bits8_eq {bs : List XedBitVal} {b byte : UInt8} {v : Nat}
    (hb : bits8ToByte? bs = some b) (hm : matchBitVals bs (byteBitsMSB byte) = some v) :
    byte = b := by
  unfold bits8ToByte? at hb
  cases hlen : (bs.length == 8) with
  | false => simp [hlen] at hb
  | true =>
    simp only [hlen, ↓reduceIte, Option.map_eq_some_iff] at hb
    rcases hb with ⟨n, hn, rfl⟩
    have h8 : bs.length = 8 := beq_iff_eq.mp hlen
    obtain ⟨hbits, rfl⟩ := matchBitVals_go_bitsToNatAux_eq bs (byteBitsMSB byte) 0 n v hn hm
    have hfold : (byteBitsMSB byte).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 =
        byte.toNat := foldl_byteBitsMSB_eq byte
    have hval := matchBitVals_go_eq_foldl bs (byteBitsMSB byte) 0 v (by simp [byteBitsMSB, h8]) hm
    have heq : byte.toNat = v := hfold.symm.trans hval.symm
    have hbv : (UInt8.ofNat v).toNat = v := by
      have hlt : v < 256 := by rw [← heq]; exact byte.toNat_lt
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (heq.trans hbv.symm))

private theorem bitsToNatAux_bound :
    ∀ (bs : List XedBitVal) (acc n : Nat),
      bitsToNatAux acc bs = some n →
      acc * 2 ^ bs.length ≤ n ∧ n < (acc + 1) * 2 ^ bs.length
  | [], acc, n, h => by simp [bitsToNatAux] at h; subst h; simp
  | .b0 :: rest, acc, n, h => by
    simp only [bitsToNatAux] at h
    obtain ⟨h1, h2⟩ := bitsToNatAux_bound rest (acc * 2) n h
    have hp : 2 ^ (XedBitVal.b0 :: rest).length = 2 * 2 ^ rest.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hp, ← Nat.mul_assoc]
    have hmul : (acc * 2 + 1) * 2 ^ rest.length ≤ (acc + 1) * (2 * 2 ^ rest.length) := by
      have heq : acc * 2 + 2 = (acc + 1) * 2 := by omega
      calc (acc * 2 + 1) * 2 ^ rest.length
        _ ≤ (acc * 2 + 2) * 2 ^ rest.length := Nat.mul_le_mul_right _ (by omega)
        _ = (acc + 1) * (2 * 2 ^ rest.length) := by rw [heq, Nat.mul_assoc]
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hmul⟩
  | .b1 :: rest, acc, n, h => by
    simp only [bitsToNatAux] at h
    obtain ⟨h1, h2⟩ := bitsToNatAux_bound rest (acc * 2 + 1) n h
    have hp : 2 ^ (XedBitVal.b1 :: rest).length = 2 * 2 ^ rest.length := by
      simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
    rw [hp]
    have hmul1 : acc * (2 * 2 ^ rest.length) ≤ (acc * 2 + 1) * 2 ^ rest.length := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    have hmul2 : (acc * 2 + 1 + 1) * 2 ^ rest.length = (acc + 1) * (2 * 2 ^ rest.length) := by
      have heq : acc * 2 + 1 + 1 = (acc + 1) * 2 := by omega
      rw [heq, Nat.mul_assoc]
    exact ⟨Nat.le_trans hmul1 h1, hmul2 ▸ h2⟩
  | .wild :: _, _, _, h => by simp [bitsToNatAux] at h

private theorem matchBitVals_bits5_eq {bs : List XedBitVal} {hi v : Nat} {bits5 : List Bool}
    (h5 : bits5ToNat? bs = some hi) (_hlen : bits5.length = 5)
    (hm : matchBitVals bs bits5 = some v) : v = hi := by
  unfold bits5ToNat? at h5
  cases hl : (bs.length == 5) with
  | false => simp [hl] at h5
  | true =>
    simp only [hl, ↓reduceIte] at h5
    exact (matchBitVals_go_bitsToNatAux_eq bs bits5 0 hi v h5 hm).2

private theorem matchBitVals_regPat_eq {rp : List XedBitVal} {rf : Option Nat}
    {bits3 : List Bool} {v : Nat} (hrp : parseRegPat? rp = some rf)
    (_hlen : bits3.length = 3) (hm : matchBitVals rp bits3 = some v) :
    rf.all (· == v) = true := by
  unfold parseRegPat? at hrp
  split at hrp
  · cases hrp; rfl
  · split at hrp
    · next h3 =>
      simp only [Option.map_eq_some_iff] at hrp
      rcases hrp with ⟨n, hn, rfl⟩
      have heq := (matchBitVals_go_bitsToNatAux_eq rp bits3 0 n v hn hm).2
      simp [heq]
    · cases hrp

private theorem byteBitsMSB_take5_fold (b : UInt8) :
    ((byteBitsMSB b).take 5).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = b.toNat / 8 :=
  (byteBitsMSB_folds_mem b).2.1

private theorem byteBitsMSB_take2_fold (b : UInt8) :
    ((byteBitsMSB b).take 2).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 = b.toNat / 64 :=
  (byteBitsMSB_folds_mem b).2.2.1

private theorem byteBitsMSB_mid3_fold (b : UInt8) :
    (((byteBitsMSB b).drop 2).take 3).foldl (fun a bit => a * 2 + if bit then 1 else 0) 0 =
      (b.toNat / 8) % 8 :=
  (byteBitsMSB_folds_mem b).2.2.2

private theorem bytesMatchOpcodes_append_singleton (bytes : ByteArray) (off₀ : Nat)
    (ops : List UInt8) (b : UInt8)
    (h1 : bytesMatchOpcodes bytes off₀ ops = true)
    (h2 : readByteAt? bytes (off₀ + ops.length) = some b) :
    bytesMatchOpcodes bytes off₀ (ops ++ [b]) = true := by
  induction ops generalizing off₀ with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at h2
    simp [bytesMatchOpcodes, h2]
  | cons x xs ih =>
    simp only [List.cons_append, bytesMatchOpcodes] at h1 ⊢
    cases hr : readByteAt? bytes off₀ with
    | none => rw [hr] at h1; cases h1
    | some b' =>
      simp only [hr, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, ?_⟩
      have h2' : readByteAt? bytes ((off₀ + 1) + xs.length) = some b := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h2
      exact ih (off₀ + 1) h1.2 h2'

private theorem matchBitVals_b0_3_byte (byte : UInt8) {v3 : Nat}
    (hm : matchBitVals [.b0, .b0, .b0] (((byteBitsMSB byte).drop 5).take 3) = some v3) :
    byte.toNat % 8 = 0 := by
  unfold byteBitsMSB matchBitVals matchBitVals.go at hm
  cases h4 : ((byte.toNat / 4) % 2 == 1) <;>
    cases h2 : ((byte.toNat / 2) % 2 == 1) <;>
    cases h1 : (byte.toNat % 2 == 1) <;>
    simp only [h4, h2, h1, List.drop, List.take] at hm
  all_goals first
    | (cases hm; done)
    | (simp only [beq_eq_false_iff_ne] at h4 h2 h1; omega)

public theorem evalGuard_eq_iff {env : FieldEnv} {fld : String} {op : XedGuardOp} {v : Nat} :
    evalGuard env fld op v = true ↔
      match op with | .eq => env.get fld = v | .neq => env.get fld ≠ v := by
  cases op <;> simp [evalGuard]

public structure ScanPrefixInv (st : PatScanState) (env₁ : FieldEnv)
    (bytes : ByteArray) (off₀ : Nat) : Prop where
  seen_nt_mod : st.seenModrmNt = true → st.modIs3? = some false
  mod_none_reg : st.modIs3? = none → st.regFixed? = none
  opcodes_ok : bytesMatchOpcodes bytes off₀ st.opcodes = true
  srm_ok : ∀ base, st.srmBase? = some base →
    ∃ b, readByteAt? bytes (off₀ + st.opcodes.length) = some b ∧
      base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8
  mod_ok : ∀ m, st.modIs3? = some m →
    ∃ b, readByteAt? bytes (off₀ + st.opcodes.length) = some b ∧
      (b.toNat / 64 == 3) = m ∧ st.regFixed?.all (· == ((b.toNat / 8) % 8)) = true
  osz_ok : ∀ b, st.req66? = some b → (env₁.get "OSZ" == 1) = b
  rep_f3 : st.reqF3 = true → env₁.get "REP" = 3
  rep_0 : st.seenRep0 = true → env₁.get "REP" = 0
  rexw_ok : ∀ b, st.reqRexW? = some b → (env₁.get "REXW" == 1) = b
  vexpp_ok : st.seenVexPp = true → env₁.get "VEX_PREFIX" = st.vexPp
  vexvl_ok : st.seenVexVl = true → env₁.get "VL" = st.vexVl

@[expose] public def scanCurOk (st : PatScanState) (off₀ curOff : Nat) : Prop :=
  (st.modIs3?.isSome || st.seenModrmNt || st.immShape != .none) = false →
  curOff = off₀ + st.opcodes.length + (if st.srmBase?.isSome then 1 else 0)

private theorem applyGuardState_inv {st st' : PatScanState} {env env₁ : FieldEnv}
    {bytes : ByteArray} {off₀ : Nat} {fld : String} {op : XedGuardOp} {v : Nat}
    {rest : List XedPatTok}
    (henv : envPrefixOk env₁ env (.guard fld op v :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (heval : evalGuard env fld op v = true)
    (hg : applyGuardState st fld op v = some st') :
    ScanPrefixInv st' env₁ bytes off₀ := by
  have hgEq := evalGuard_eq_iff.mp heval
  have hosz : fld = "OSZ" → env.get "OSZ" = env₁.get "OSZ" := by
    intro hfld; subst hfld
    rcases henv.2 with hno | ho
    · cases hno
    · exact ho
  have hrep := henv.1 "REP" (by decide)
  have hrexw := henv.1 "REXW" (by decide)
  have hvpp := henv.1 "VEX_PREFIX" (by decide)
  have hvl := henv.1 "VL" (by decide)
  unfold applyGuardState at hg
  split at hg
  all_goals
    first
    | (cases hg; done)
    | (cases hg; exact { hinv with }; done)
    | (cases hg; exact { hinv with vexpp_ok := fun _ => hvpp ▸ hgEq }; done)
    | (cases hg; exact { hinv with vexvl_ok := fun _ => hvl ▸ hgEq }; done)
    | (split at hg <;> (try split at hg) <;> cases hg <;> first
      | (exact { hinv with }; done)
      | (refine { hinv with
          osz_ok := ?_, rep_f3 := ?_, rep_0 := ?_, rexw_ok := ?_, vexpp_ok := ?_,
          vexvl_ok := ?_ } <;>
        first
        | exact hinv.osz_ok
        | exact hinv.rep_f3
        | exact hinv.rep_0
        | exact hinv.rexw_ok
        | exact hinv.vexpp_ok
        | exact hinv.vexvl_ok
        | (intro b hb; cases hb; simp [← hosz rfl, hgEq]; done)
        | (intro _; exact hrep ▸ hgEq; done)
        | (intro b hb; cases hb; simp [← hrexw, hgEq]; done)
        | (intro _; exact hvpp ▸ hgEq; done)
        | (intro _; exact hvl ▸ hgEq; done)))

private theorem applyGuardState_curOk {st st' : PatScanState} {off₀ curOff : Nat}
    {fld : String} {op : XedGuardOp} {v : Nat}
    (hcur : scanCurOk st off₀ curOff) (hg : applyGuardState st fld op v = some st') :
    scanCurOk st' off₀ curOff := by
  unfold applyGuardState at hg
  split at hg
  all_goals
    first
    | (cases hg; done)
    | (cases hg; exact hcur; done)
    | (split at hg <;> (try split at hg) <;> cases hg <;> exact hcur; done)

private theorem step_bits_srm0_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (bs : List XedBitVal) (rest2 : List XedPatTok) (st stEnd : PatScanState)
    (env : FieldEnv) (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hcur : scanCurOk st off₀ curOff)
    (henv : envPrefixOk env₁ env
      (.bits bs :: .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hscan :
      (match bits5ToNat? bs with
      | some hi =>
        if st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none || st.seenModrmNt
        then none
        else scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] } rest2
      | none => none) = some stEnd)
    (hmat : matchPatToks bytes
      (.bits bs :: .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2)
      env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1,
      scanPatToks st1 rest2 = some stEnd ∧
      matchPatToks bytes rest2 env1 curOff1 [] = some (env₂, off₂) ∧
      envPrefixOk env₁ env1 rest2 ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧ scanCurOk st1 off₀ curOff1 := by
  cases hb5 : bits5ToNat? bs with
  | none => rw [hb5] at hscan; cases hscan
  | some hi =>
    rw [hb5] at hscan; dsimp only at hscan
    split at hscan
    · cases hscan
    · next hnot =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnot
      have hcurOff : curOff = off₀ + st.opcodes.length := by
        have ho := hcur (by simp [hnot.1.1.2, hnot.2, hnot.1.2])
        simp [hnot.1.1.1] at ho; exact ho
      have hlen5 : bs.length = 5 := by
        unfold bits5ToNat? at hb5
        split at hb5
        · next h => exact beq_iff_eq.mp h
        · cases hb5
      have hhi32 : hi < 32 := by
        unfold bits5ToNat? at hb5
        split at hb5
        · next h =>
          have h5 := beq_iff_eq.mp h
          have hb := bitsToNatAux_bound bs 0 hi hb5
          rw [h5] at hb; simpa using hb.2
        · cases hb5
      simp only [matchPatToks, hlen5] at hmat
      rw [takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
      cases hrb : readByteAt? bytes curOff with
      | none => rw [hrb] at hmat; cases hmat
      | some byte =>
        rw [hrb] at hmat; dsimp only at hmat
        cases hm5 : matchBitVals bs ((byteBitsMSB byte).take 5) with
        | none => rw [hm5] at hmat; cases hmat
        | some v5 =>
          rw [hm5] at hmat; dsimp only at hmat
          have hv5Eq : v5 = hi := matchBitVals_bits5_eq hb5 (by simp [byteBitsMSB]) hm5
          have hval5 := matchBitVals_go_eq_foldl bs ((byteBitsMSB byte).take 5) 0 v5
            (by simp [hlen5, byteBitsMSB]) hm5
          have hdiv : byte.toNat / 8 = hi := by
            rw [← hv5Eq, hval5, byteBitsMSB_take5_fold]
          have hlen3 : ([XedBitVal.b0, .b0, .b0] : List XedBitVal).length = 3 := rfl
          have hdrop5len : ((byteBitsMSB byte).drop 5).length = 3 := by simp [byteBitsMSB]
          rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by omega)] at hmat
          dsimp only at hmat
          cases hm3 : matchBitVals [.b0, .b0, .b0] (((byteBitsMSB byte).drop 5).take 3) with
          | none => rw [hm3] at hmat; cases hmat
          | some v3 =>
            rw [hm3] at hmat; dsimp only at hmat
            have hdrop8 : ((byteBitsMSB byte).drop 5).drop 3 = [] := by simp [byteBitsMSB]
            rw [hdrop8] at hmat
            split at hmat
            · have hmod0 : byte.toNat % 8 = 0 := matchBitVals_b0_3_byte byte hm3
              have hbyteEq : byte = UInt8.ofNat (hi * 8) := by
                apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                have hnat : (UInt8.ofNat (hi * 8)).toNat = hi * 8 :=
                  toNat_ofNat_lt_256 (by omega)
                simp only [UInt8.toNat_toBitVec]; rw [hnat]; omega
              subst hbyteEq
              have henv' : envPrefixOk env₁ (env.set "SRM" v3) rest2 :=
                envPrefixOk_set_ne (by decide)
                  (envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail henv)))
              have hinv' : ScanPrefixInv { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
                  env₁ bytes off₀ :=
                { hinv with
                  opcodes_ok := bytesMatchOpcodes_append_singleton bytes off₀ st.opcodes
                    (UInt8.ofNat (hi * 8)) hinv.opcodes_ok (hcurOff ▸ hrb)
                  srm_ok := fun base hs => by
                    have h := hnot.1.1.1; rw [hs] at h; cases h
                  mod_ok := fun m hm => by
                    have h := hnot.1.1.2; rw [hm] at h; cases h }
              have hcur' : scanCurOk { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
                  off₀ (curOff + 1) := fun _ => by
                simp only [List.length_append, List.length_singleton, hnot.1.1.1,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                omega
              exact ⟨{ st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] },
                env.set "SRM" v3, curOff + 1, hscan, hmat, henv', hinv', hcur'⟩
            · cases hmat

local macro "xed_scan_step!" ih:term "," rest:term "," st:term "," env:term "," off:term ","
    hsafe:term "," henv:term "," hinv:term "," hcur:term "," hscan:term "," hmat:term : tactic =>
  `(tactic| exact $ih _ _ _ $rest $st _ $env $off $hsafe $henv $hinv $hcur $hscan $hmat)

public theorem matchPatToks_scanPatToks_prefix (bytes : ByteArray) (env₁ : FieldEnv)
    (off₀ : Nat) :
    ∀ (toks : List XedPatTok) (st stEnd : PatScanState) (env : FieldEnv) (curOff : Nat)
      {env₂ : FieldEnv} {off₂ : Nat},
      safePrefixToks toks →
      envPrefixOk env₁ env toks →
      ScanPrefixInv st env₁ bytes off₀ →
      scanCurOk st off₀ curOff →
      scanPatToks st toks = some stEnd →
      matchPatToks bytes toks env curOff [] = some (env₂, off₂) →
      ScanPrefixInv stEnd env₁ bytes off₀
  | [], st, stEnd, env, curOff, env₂, off₂, _, _, hinv, _, hscan, _ => by
    simp only [scanPatToks, Option.some.injEq] at hscan
    subst hscan; exact hinv
  | .guard fld op v :: rest, st, stEnd, env, curOff, env₂, off₂,
      hsafe, henv, hinv, hcur, hscan, hmat => by
    simp only [scanPatToks, bind, Option.bind] at hscan
    cases hg : applyGuardState st fld op v with
    | none => rw [hg] at hscan; cases hscan
    | some st' =>
      rw [hg] at hscan; dsimp only at hscan
      simp only [matchPatToks] at hmat
      split at hmat
      · next heval =>
        xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st', env, curOff,
          (safePrefixToks_tail hsafe), (envPrefixOk_tail henv),
          (applyGuardState_inv henv hinv heval hg), (applyGuardState_curOk hcur hg), hscan, hmat
      · cases hmat
  | .nt nm :: rest, st, stEnd, env, curOff, env₂, off₂, hsafe, henv, hinv, hcur, hscan, hmat => by
    simp only [matchPatToks, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hmat
    cases hev : evalPatternNt bytes curOff env nm with
    | none => rw [hev] at hmat; cases hmat
    | some r1 =>
      rw [hev] at hmat; dsimp only at hmat
      have hsafeR := safePrefixToks_tail hsafe
      have henv' : envPrefixOk env₁ r1.1 rest := by
        refine ⟨fun fld hmem => ?_, ?_⟩
        · have henvF := henv.1 fld hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hne : fld ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
              "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"] := by
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          exact (evalPatternNt_preserves bytes curOff env nm hne hev).trans henvF
        · cases hres : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
              nm == "REFINING66" || nm == "IGNORE66")
          · have hoszEq := evalPatternNt_preserves_osz bytes curOff env nm hres hev
            exact (envPrefixOk_tail henv).2.elim Or.inl (fun ho => Or.inr (hoszEq.trans ho))
          · have hno := hsafe.2
            simp only [noOszAfterReset, hres, ↓reduceIte] at hno
            exact Or.inl hno
      unfold scanPatToks at hscan
      split at hscan
      · split at hscan
        · cases hscan
        · next _ hnot =>
          have hinv' : ScanPrefixInv { st with seenModrmNt := true } env₁ bytes off₀ :=
            { hinv with
              seen_nt_mod := fun _ => by
                simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hnot
                exact hnot.1.1 }
          have hcur' : scanCurOk { st with seenModrmNt := true } off₀ r1.2 := fun hf => by
            simp at hf
          xed_scan_step! matchPatToks_scanPatToks_prefix, rest, _, r1.1, r1.2,
            hsafeR, henv', hinv', hcur', hscan, hmat
      · split at hscan
        · next _ hm =>
          have heq : nm = "DF64" := beq_iff_eq.mp hm
          have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
          xed_scan_step! matchPatToks_scanPatToks_prefix, rest, { st with hasDf64 := true },
            r1.1, r1.2, hsafeR, henv', { hinv with }, (fun hf => hr1 ▸ hcur hf), hscan, hmat
        · split at hscan
          · next _ _ hf64 =>
            have heq : nm = "FORCE64" := beq_iff_eq.mp hf64
            have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
            xed_scan_step! matchPatToks_scanPatToks_prefix, rest, { st with hasForce64 := true },
              r1.1, r1.2, hsafeR, henv', { hinv with }, (fun hf => hr1 ▸ hcur hf), hscan, hmat
          · split at hscan
            · next _ _ _ him66 =>
              have heq : nm = "IMMUNE66" := beq_iff_eq.mp him66
              have hr1 : r1.2 = curOff := by
                rw [heq] at hev
                simp only [evalPatternNt] at hev
                split at hev <;> cases hev; rfl
              xed_scan_step! matchPatToks_scanPatToks_prefix, rest,
                { st with seenImmune66 := true }, r1.1, r1.2,
                hsafeR, henv', { hinv with }, (fun hf => hr1 ▸ hcur hf), hscan, hmat
            · split at hscan
              · next _ _ _ _ href66 =>
                have hr1 : r1.2 = curOff := by
                  simp only [Bool.or_eq_true, beq_iff_eq] at href66
                  rcases href66 with rfl | rfl <;> (cases hev; rfl)
                xed_scan_step! matchPatToks_scanPatToks_prefix, rest,
                  { st with seenRefining66 := true }, r1.1, r1.2,
                  hsafeR, henv', { hinv with }, (fun hf => hr1 ▸ hcur hf), hscan, hmat
              · split at hscan
                · next _ _ _ _ _ hloop =>
                  split at hscan
                  · cases hscan
                  · have heq : nm = "IMMUNE66_LOOP64" := beq_iff_eq.mp hloop
                    have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                    xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st, r1.1, r1.2,
                      hsafeR, henv', hinv, (fun hf => hr1 ▸ hcur hf), hscan, hmat
                · split at hscan
                  · next _ _ _ _ _ _ himm =>
                    have hr1 : r1.2 = curOff := by
                      unfold evalPatternNt at hev
                      simp only [Bool.or_eq_true, beq_iff_eq] at himm
                      rcases himm with (rfl | rfl) | rfl <;> (cases hev; rfl)
                    xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st, r1.1, r1.2,
                      hsafeR, henv', hinv, (fun hf => hr1 ▸ hcur hf), hscan, hmat
                  · cases hnt : ntImmShape? nm with
                    | none => rw [hnt] at hscan; cases hscan
                    | some ish =>
                      rw [hnt] at hscan; dsimp only at hscan
                      split at hscan
                      · cases hscan
                      · have hcur' : scanCurOk { st with immShape := ish } off₀ r1.2 := fun hf => by
                          have hne : ish ≠ .none := by
                            unfold ntImmShape? at hnt
                            split at hnt <;> cases hnt <;> decide
                          simp [hne] at hf
                        xed_scan_step! matchPatToks_scanPatToks_prefix, rest,
                          { st with immShape := ish }, r1.1, r1.2,
                          hsafeR, henv', { hinv with }, hcur', hscan, hmat
  | .bits bs :: rest, st, stEnd, env, curOff, env₂, off₂, hsafe, henv, hinv, hcur, hscan, hmat => by
    unfold scanPatToks at hscan
    cases hb8 : bits8ToByte? bs with
    | some b =>
      rw [hb8] at hscan; dsimp only at hscan
      split at hscan
      · cases hscan
      · next hnot =>
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnot
        have hlen8 : bs.length = 8 := by
          unfold bits8ToByte? at hb8
          split at hb8
          · next h => exact beq_iff_eq.mp h
          · cases hb8
        have hcurOff : curOff = off₀ + st.opcodes.length := by
          have ho := hcur (by simp [hnot.1.1.2, hnot.2, hnot.1.2])
          simp [hnot.1.1.1] at ho; exact ho
        simp only [matchPatToks, hlen8] at hmat
        rw [takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
        cases hrb : readByteAt? bytes curOff with
        | none => rw [hrb] at hmat; cases hmat
        | some byte =>
          rw [hrb] at hmat; dsimp only at hmat
          have htake8 : (byteBitsMSB byte).take 8 = byteBitsMSB byte :=
            List.take_of_length_le (by simp [byteBitsMSB])
          have hdrop8 : (byteBitsMSB byte).drop 8 = [] :=
            List.drop_of_length_le (by simp [byteBitsMSB])
          rw [htake8, hdrop8] at hmat
          cases hm : matchBitVals bs (byteBitsMSB byte) with
          | none => rw [hm] at hmat; cases hmat
          | some _ =>
            rw [hm] at hmat; dsimp only at hmat
            have hbyteEq : byte = b := matchBitVals_bits8_eq hb8 hm
            subst hbyteEq
            have hinv' : ScanPrefixInv { st with opcodes := st.opcodes ++ [byte] } env₁
                bytes off₀ :=
              { hinv with
                opcodes_ok := bytesMatchOpcodes_append_singleton bytes off₀ st.opcodes byte
                  hinv.opcodes_ok (hcurOff ▸ hrb)
                srm_ok := fun base hs => by
                  have h := hnot.1.1.1; rw [hs] at h; cases h
                mod_ok := fun m hm => by
                  have h := hnot.1.1.2; rw [hm] at h; cases h }
            have hcur' : scanCurOk { st with opcodes := st.opcodes ++ [byte] } off₀ (curOff + 1) :=
              fun _ => by
                simp only [List.length_append, List.length_singleton, hnot.1.1.1,
                  Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                omega
            xed_scan_step! matchPatToks_scanPatToks_prefix, rest, _, env, (curOff + 1),
              (safePrefixToks_tail hsafe), (envPrefixOk_tail henv), hinv', hcur', hscan, hmat
    | none =>
      rw [hb8] at hscan; dsimp only at hscan
      split at hscan
      · next rest2 =>
        cases hb5 : bits5ToNat? bs with
        | none => rw [hb5] at hscan; cases hscan
        | some hi =>
          rw [hb5] at hscan; dsimp only at hscan
          split at hscan
          · cases hscan
          · next hnot =>
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hnot
            have hsntF : st.seenModrmNt = false := by
              cases hsn : st.seenModrmNt
              · rfl
              · have hm := hinv.seen_nt_mod hsn; simp [hm] at hnot
            have hcurOff : curOff = off₀ + st.opcodes.length := by
              have ho := hcur (by simp [hnot.1.2, hsntF, hnot.2])
              simp [hnot.1.1] at ho; exact ho
            have hlen5 : bs.length = 5 := by
              unfold bits5ToNat? at hb5
              split at hb5
              · next h => exact beq_iff_eq.mp h
              · cases hb5
            have hhi32 : hi < 32 := by
              unfold bits5ToNat? at hb5
              split at hb5
              · next h =>
                have h5 := beq_iff_eq.mp h
                have hb := bitsToNatAux_bound bs 0 hi hb5
                rw [h5] at hb; simpa using hb.2
              · cases hb5
            simp only [matchPatToks, hlen5] at hmat
            rw [takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
            cases hrb : readByteAt? bytes curOff with
            | none => rw [hrb] at hmat; cases hmat
            | some byte =>
              rw [hrb] at hmat; dsimp only at hmat
              cases hm5 : matchBitVals bs ((byteBitsMSB byte).take 5) with
              | none => rw [hm5] at hmat; cases hmat
              | some v5 =>
                rw [hm5] at hmat; dsimp only at hmat
                have hv5Eq : v5 = hi := matchBitVals_bits5_eq hb5
                  (by simp [byteBitsMSB]) hm5
                have hval5 := matchBitVals_go_eq_foldl bs ((byteBitsMSB byte).take 5) 0 v5
                  (by simp [hlen5, byteBitsMSB]) hm5
                have hdiv : byte.toNat / 8 = hi := by
                  rw [← hv5Eq, hval5, byteBitsMSB_take5_fold]
                have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
                have hdrop5len : ((byteBitsMSB byte).drop 5).length = 3 := by simp [byteBitsMSB]
                rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by omega)] at hmat
                dsimp only at hmat
                cases hm3 : matchBitVals [.wild, .wild, .wild]
                    (((byteBitsMSB byte).drop 5).take 3) with
                | none => rw [hm3] at hmat; cases hmat
                | some v3 =>
                  rw [hm3] at hmat; dsimp only at hmat
                  have hdrop8 : ((byteBitsMSB byte).drop 5).drop 3 = [] := by
                    simp [byteBitsMSB]
                  rw [hdrop8] at hmat
                  have henv' : envPrefixOk env₁ (env.set "SRM" v3) rest2 :=
                    envPrefixOk_set_ne (by decide)
                      (envPrefixOk_tail (envPrefixOk_tail henv))
                  have hbaseNat : (UInt8.ofNat (hi * 8)).toNat = hi * 8 :=
                    toNat_ofNat_lt_256 (by omega)
                  have hinv' : ScanPrefixInv { st with srmBase? := some (UInt8.ofNat (hi * 8)) }
                      env₁ bytes off₀ :=
                    { hinv with
                      srm_ok := fun base hs => by
                        cases hs
                        exact ⟨byte, hcurOff ▸ hrb, by rw [hbaseNat]; omega,
                          by rw [hbaseNat]; omega⟩ }
                  have hcur' : scanCurOk { st with srmBase? := some (UInt8.ofNat (hi * 8)) }
                      off₀ (curOff + 1) := fun _ => by simp [hcurOff]
                  xed_scan_step! matchPatToks_scanPatToks_prefix, rest2, _, (env.set "SRM" v3),
                    (curOff + 1), (safePrefixToks_tail (safePrefixToks_tail hsafe)),
                    henv', hinv', hcur', hscan, hmat
      · next rest2 =>
        obtain ⟨st1, env1, curOff1, hscan', hmat', henv', hinv', hcur'⟩ :=
          step_bits_srm0_prefix bytes env₁ off₀ bs rest2 st stEnd env curOff hcur henv hinv
            hscan hmat
        xed_scan_step! matchPatToks_scanPatToks_prefix, rest2, st1, env1, curOff1,
          (safePrefixToks_tail (safePrefixToks_tail (safePrefixToks_tail hsafe))),
          henv', hinv', hcur', hscan', hmat'
      · cases hscan
  | .capture fld modPat :: rest, st, stEnd, env, curOff, env₂, off₂,
      hsafe, henv, hinv, hcur, hscan, hmat => by
    have hcase : ∃ (op : XedGuardOp) (rp : List XedBitVal) (rf : Option Nat)
        (rest2 : List XedPatTok),
        fld = "MOD" ∧
        ((modPat = [.b1, .b1] ∧ op = .eq) ∨ (modPat = [.wild, .wild] ∧ op = .neq)) ∧
        rest = .guard "MOD" op 3 :: .capture "REG" rp ::
          .capture "RM" [.wild, .wild, .wild] :: rest2 ∧
        (st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = false ∧
        parseRegPat? rp = some rf ∧
        scanPatToks { st with modIs3? := some (op == .eq), regFixed? := rf } rest2 =
          some stEnd := by
      cases rest with
      | nil => simp [scanPatToks] at hscan
      | cons t1 r1 =>
        cases t1 with
        | bits _ | capture _ _ | nt _ => simp [scanPatToks] at hscan
        | guard f1 o1 v1 =>
          cases r1 with
          | nil => simp [scanPatToks] at hscan
          | cons t2 r2 =>
            cases t2 with
            | bits _ | guard _ _ _ | nt _ => simp [scanPatToks] at hscan
            | capture f2 p2 =>
              cases r2 with
              | nil => simp [scanPatToks] at hscan
              | cons t3 rest2 =>
                cases t3 with
                | bits _ | guard _ _ _ | nt _ => simp [scanPatToks] at hscan
                | capture f3 p3 =>
                  by_cases hcond : fld = "MOD" ∧ f1 = "MOD" ∧ v1 = 3 ∧ f2 = "REG" ∧ f3 = "RM" ∧
                      p3 = [.wild, .wild, .wild] ∧
                      ((modPat = [.b1, .b1] ∧ o1 = .eq) ∨ (modPat = [.wild, .wild] ∧ o1 = .neq))
                  · rcases hcond with ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
                    · simp only [scanPatToks] at hscan
                      split at hscan
                      · cases hscan
                      · next hnot =>
                        simp only [bind, Option.bind_eq_some_iff] at hscan
                        rcases hscan with ⟨rf, hrp, hs⟩
                        exact ⟨.eq, p2, rf, rest2, rfl, Or.inl ⟨rfl, rfl⟩, rfl,
                          Bool.eq_false_iff.mpr hnot, hrp, hs⟩
                    · simp only [scanPatToks] at hscan
                      split at hscan
                      · cases hscan
                      · next hnot =>
                        simp only [bind, Option.bind_eq_some_iff] at hscan
                        rcases hscan with ⟨rf, hrp, hs⟩
                        exact ⟨.neq, p2, rf, rest2, rfl, Or.inr ⟨rfl, rfl⟩, rfl,
                          Bool.eq_false_iff.mpr hnot, hrp, hs⟩
                  · exfalso
                    rw [scanPatToks.eq_9] at hscan
                    · cases hscan
                    all_goals
                      repeat intro
                      rename_i heq
                      cases heq
                      try
                        first
                        | exact hcond ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
                        | exact hcond ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩
    rcases hcase with ⟨op, rp, rf, rest2, rfl, hmodOp, rfl, hnotT, hrp, hmodEq⟩
    have hnot : st.modIs3?.isSome = false ∧ st.srmBase?.isSome = false ∧
        (st.immShape != .none) = false := by
      simp only [Bool.or_eq_false_iff] at hnotT
      exact ⟨hnotT.1.1, hnotT.1.2, hnotT.2⟩
    have hsntF : st.seenModrmNt = false := by
      cases hsn : st.seenModrmNt
      · rfl
      · have hm := hinv.seen_nt_mod hsn; simp [hm] at hnot
    have hcurOff : curOff = off₀ + st.opcodes.length := by
      have ho := hcur (by simp [hnot.1, hsntF, hnot.2.2])
      simp [hnot.2.1] at ho; exact ho
    have hlenMod : modPat.length = 2 := by
      rcases hmodOp with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    simp only [matchPatToks, hlenMod] at hmat
    rw [takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
    cases hrb : readByteAt? bytes curOff with
    | none => rw [hrb] at hmat; cases hmat
    | some byte =>
      rw [hrb] at hmat; dsimp only at hmat
      cases hmm : matchBitVals modPat ((byteBitsMSB byte).take 2) with
      | none => rw [hmm] at hmat; cases hmat
      | some vMod =>
        rw [hmm] at hmat; dsimp only at hmat
        have hvModEq : vMod = byte.toNat / 64 := by
          have hv := matchBitVals_go_eq_foldl modPat ((byteBitsMSB byte).take 2) 0 vMod
            (by simp [hlenMod, byteBitsMSB]) hmm
          rw [hv, byteBitsMSB_take2_fold]
        split at hmat
        · next hevg =>
          have hge := evalGuard_eq_iff.mp hevg
          rw [FieldEnv.get_set_eq, hvModEq] at hge
          have hm3 : (byte.toNat / 64 == 3) = (op == .eq) := by
            rcases hmodOp with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · simp only at hge; simp [hge]
            · simp only at hge; simp [beq_false_of_ne hge]
          have hdrop2 : ((byteBitsMSB byte).drop 2).length = 6 := by simp [byteBitsMSB]
          have hrpLen : rp.length = 3 := by
            unfold parseRegPat? at hrp
            split at hrp
            · next h => rw [beq_iff_eq.mp h]; rfl
            · split at hrp
              · next h => exact beq_iff_eq.mp h
              · cases hrp
          rw [hrpLen, takeBits_buf_le bytes (curOff + 1) 3 _ (by rw [hdrop2]; omega)] at hmat
          dsimp only at hmat
          cases hmr : matchBitVals rp (((byteBitsMSB byte).drop 2).take 3) with
          | none => rw [hmr] at hmat; cases hmat
          | some vReg =>
            rw [hmr] at hmat; dsimp only at hmat
            have hregAll : rf.all (· == ((byte.toNat / 8) % 8)) = true := by
              have hv := matchBitVals_go_eq_foldl rp (((byteBitsMSB byte).drop 2).take 3)
                0 vReg (by simp [hrpLen, byteBitsMSB]) hmr
              have hvEq : vReg = (byte.toNat / 8) % 8 := hv.trans (byteBitsMSB_mid3_fold byte)
              rw [← hvEq]
              exact matchBitVals_regPat_eq hrp (by simp [byteBitsMSB]) hmr
            have hdrop5 : (((byteBitsMSB byte).drop 2).drop 3).length = 3 := by
              simp [byteBitsMSB]
            have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
            rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by rw [hdrop5]; omega)] at hmat
            dsimp only at hmat
            cases hmrm : matchBitVals [.wild, .wild, .wild]
                ((((byteBitsMSB byte).drop 2).drop 3).take 3) with
            | none => rw [hmrm] at hmat; cases hmat
            | some vRm =>
              rw [hmrm] at hmat; dsimp only at hmat
              have hdrop8 : (((byteBitsMSB byte).drop 2).drop 3).drop 3 = [] := by
                simp [byteBitsMSB]
              rw [hdrop8] at hmat
              have henv' : envPrefixOk env₁
                  (((env.set "MOD" vMod).set "REG" vReg).set "RM" vRm) rest2 :=
                envPrefixOk_set_ne (by decide) (envPrefixOk_set_ne (by decide)
                  (envPrefixOk_set_ne (by decide)
                    (envPrefixOk_tail (envPrefixOk_tail
                      (envPrefixOk_tail (envPrefixOk_tail henv))))))
              have hinv' : ScanPrefixInv
                  { st with modIs3? := some (op == .eq), regFixed? := rf }
                  env₁ bytes off₀ :=
                { hinv with
                  seen_nt_mod := fun h => absurd h (by simp [hsntF])
                  mod_none_reg := fun h => by simp at h
                  mod_ok := fun m hm => by
                    cases hm
                    exact ⟨byte, hcurOff ▸ hrb, hm3, hregAll⟩ }
              have hcur' : scanCurOk { st with modIs3? := some (op == .eq), regFixed? := rf }
                  off₀ (curOff + 1) := fun hf => by simp at hf
              xed_scan_step! matchPatToks_scanPatToks_prefix, rest2, _,
                (((env.set "MOD" vMod).set "REG" vReg).set "RM" vRm),
                (curOff + 1),
                (safePrefixToks_tail (safePrefixToks_tail
                  (safePrefixToks_tail (safePrefixToks_tail hsafe)))),
                henv', hinv', hcur', hmodEq, hmat
        · cases hmat
termination_by toks => toks.length

/-! ## 5. Chunk Coverage, Rule Disjointness & Prefix Compatibility Helpers -/

public theorem exists_chunk_of_flat :
    ∀ (cs : List (List (String × List String))) (idx : Nat)
      (hlt : idx < (cs.flatten.map fun p => (p.1, xedJoinLines p.2)).length),
      ∃ (ci bi : Nat) (hci : ci < cs.length) (hbi : bi < (cs[ci]'hci).length),
        idx = chunkPrefixSum cs ci + bi ∧
        (cs.flatten.map fun p => (p.1, xedJoinLines p.2))[idx]'hlt =
          ((cs[ci]'hci)[bi].1, xedJoinLines (cs[ci]'hci)[bi].2)
  | [], _, hlt => by simp at hlt
  | c :: rest, idx, hlt => by
    simp only [List.flatten_cons, List.map_append, List.length_append, List.length_map] at hlt
    by_cases hc : idx < c.length
    · refine ⟨0, idx, Nat.zero_lt_succ _, hc, by simp [chunkPrefixSum], ?_⟩
      simp only [List.flatten_cons, List.map_append]
      rw [List.getElem_append_left (by simpa using hc), List.getElem_map]; rfl
    · have hlt' : idx - c.length < (rest.flatten.map fun p => (p.1, xedJoinLines p.2)).length := by
        simp only [List.length_map]; omega
      obtain ⟨ci, bi, hci, hbi, heq, hget⟩ := exists_chunk_of_flat rest (idx - c.length) hlt'
      refine ⟨ci + 1, bi, Nat.succ_lt_succ hci, hbi, by simp [chunkPrefixSum]; omega, ?_⟩
      simp only [List.flatten_cons, List.map_append]
      rw [List.getElem_append_right (by simp; omega)]
      simpa [List.length_map] using hget

@[expose] public def rulesForChunk : Nat → List XedRuleEntry
  | 0 => ruleChunk0 | 1 => ruleChunk1 | 2 => ruleChunk2 | 3 => ruleChunk3
  | 4 => ruleChunk4 | 5 => ruleChunk5 | 6 => ruleChunk6 | 7 => ruleChunk7
  | 8 => ruleChunk8 | 9 => ruleChunk9 | 10 => ruleChunk10 | 11 => ruleChunk11
  | 12 => ruleChunk12 | 13 => ruleChunk13 ++ ruleChunkVecSse | 14 => ruleChunk14
  | 15 => ruleChunk15 | 16 => ruleChunk16 | 17 => ruleChunk17 ++ ruleChunkVecAvx
  | _ => []

public theorem mem_allRuleEntries_of_mem_rulesForChunk {ci : Nat} (hci : ci < 18)
    {e : XedRuleEntry} (he : e ∈ rulesForChunk ci) : e ∈ allRuleEntries := by
  have hmemChunk : ∀ c ∈ ruleChunksList, e ∈ c → e ∈ allRuleEntries := fun c hc hm =>
    List.mem_flatten.mpr ⟨c, hc, hm⟩
  match ci, he with
  | 0, h => exact hmemChunk ruleChunk0 (by simp [ruleChunksList]) h
  | 1, h => exact hmemChunk ruleChunk1 (by simp [ruleChunksList]) h
  | 2, h => exact hmemChunk ruleChunk2 (by simp [ruleChunksList]) h
  | 3, h => exact hmemChunk ruleChunk3 (by simp [ruleChunksList]) h
  | 4, h => exact hmemChunk ruleChunk4 (by simp [ruleChunksList]) h
  | 5, h => exact hmemChunk ruleChunk5 (by simp [ruleChunksList]) h
  | 6, h => exact hmemChunk ruleChunk6 (by simp [ruleChunksList]) h
  | 7, h => exact hmemChunk ruleChunk7 (by simp [ruleChunksList]) h
  | 8, h => exact hmemChunk ruleChunk8 (by simp [ruleChunksList]) h
  | 9, h => exact hmemChunk ruleChunk9 (by simp [ruleChunksList]) h
  | 10, h => exact hmemChunk ruleChunk10 (by simp [ruleChunksList]) h
  | 11, h => exact hmemChunk ruleChunk11 (by simp [ruleChunksList]) h
  | 12, h => exact hmemChunk ruleChunk12 (by simp [ruleChunksList]) h
  | 13, h =>
    rcases List.mem_append.mp h with h1 | h2
    · exact hmemChunk ruleChunk13 (by simp [ruleChunksList]) h1
    · exact hmemChunk ruleChunkVecSse (by simp [ruleChunksList]) h2
  | 14, h => exact hmemChunk ruleChunk14 (by simp [ruleChunksList]) h
  | 15, h => exact hmemChunk ruleChunk15 (by simp [ruleChunksList]) h
  | 16, h => exact hmemChunk ruleChunk16 (by simp [ruleChunksList]) h
  | 17, h =>
    rcases List.mem_append.mp h with h1 | h2
    · exact hmemChunk ruleChunk17 (by simp [ruleChunksList]) h1
    · exact hmemChunk ruleChunkVecAvx (by simp [ruleChunksList]) h2
  | _ + 18, _ => exact absurd hci (by omega)

public theorem chunkCovAll : ∀ (ci : Nat) (hci : ci < 18),
    checkChunkCovered ci (xedSubsetRawChunks[ci]'(by show ci < 18; exact hci))
      (rulesForChunk ci) = true
  | 0, _ => chunkCov0 | 1, _ => chunkCov1 | 2, _ => chunkCov2 | 3, _ => chunkCov3
  | 4, _ => chunkCov4 | 5, _ => chunkCov5 | 6, _ => chunkCov6 | 7, _ => chunkCov7
  | 8, _ => chunkCov8 | 9, _ => chunkCov9 | 10, _ => chunkCov10 | 11, _ => chunkCov11
  | 12, _ => chunkCov12 | 13, _ => chunkCov13 | 14, _ => chunkCov14 | 15, _ => chunkCov15
  | 16, _ => chunkCov16 | 17, _ => chunkCov17 | _ + 18, h => absurd h (by omega)

public theorem chunkDisjAll (e₁ e₂ : XedRuleEntry)
    (he₁ : e₁ ∈ allRuleEntries) (he₂ : e₂ ∈ allRuleEntries) :
    entryIdEq e₁ e₂ = true ∨ descsCompat e₁.desc e₂.desc = false := by
  have hall : ∀ c ∈ ruleChunksList, chunkDisjointAll c = true := by
    intro c hc
    simp only [ruleChunksList, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact chunkDisj0
    · exact chunkDisj1
    · exact chunkDisj2
    · exact chunkDisj3
    · exact chunkDisj4
    · exact chunkDisj5
    · exact chunkDisj6
    · exact chunkDisj7
    · exact chunkDisj8
    · exact chunkDisj9
    · exact chunkDisj10
    · exact chunkDisj11
    · exact chunkDisj12
    · exact chunkDisj13
    · exact chunkDisj14
    · exact chunkDisj15
    · exact chunkDisj16
    · exact chunkDisj17
    · exact chunkDisjVecSse
    · exact chunkDisjVecAvx
  obtain ⟨c₁, hc₁, hm₁⟩ := List.mem_flatten.mp he₁
  obtain ⟨c₂, hc₂, hm₂⟩ := List.mem_flatten.mp he₂
  have hd := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (hall c₁ hc₁) c₂ hc₂) e₁ hm₁) e₂ hm₂
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hd
  exact hd

private def srmOk (bytes : ByteArray) (off : Nat) : Option UInt8 → Bool
  | none => true
  | some base => match readByteAt? bytes off with
    | some b => decide (base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8)
    | none => false

private theorem opcodesCompat_of_matches (bytes : ByteArray) :
    ∀ (off₀ : Nat) (ops1 ops2 : List UInt8) (srm1 srm2 : Option UInt8),
      bytesMatchOpcodes bytes off₀ ops1 = true → srmOk bytes (off₀ + ops1.length) srm1 = true →
      bytesMatchOpcodes bytes off₀ ops2 = true → srmOk bytes (off₀ + ops2.length) srm2 = true →
      opcodesCompat ops1 srm1 ops2 srm2 = true
  | off₀, [], [], srm1, srm2, _, hs1, _, hs2 => by
    cases srm1 <;> cases srm2 <;> try rfl
    next b1 b2 =>
      simp only [srmOk, List.length_nil, Nat.add_zero] at hs1 hs2
      cases hr : readByteAt? bytes off₀ <;> simp_all [decide_eq_true_eq, opcodesCompat]; omega
  | off₀, [], b2 :: r2, srm1, _, _, hs1, hm2, _ => by
    cases srm1 with
    | none => rfl
    | some b1 =>
      simp only [srmOk, List.length_nil, Nat.add_zero] at hs1
      simp only [bytesMatchOpcodes] at hm2
      cases hr : readByteAt? bytes off₀ with
      | none => simp [hr] at hs1
      | some b =>
        simp only [hr, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hs1 hm2
        rcases hm2 with ⟨hb2, _⟩; subst hb2; simp [opcodesCompat]; exact hs1
  | off₀, b1 :: r1, [], _, srm2, hm1, _, _, hs2 => by
    cases srm2 with
    | none => rfl
    | some b2 =>
      simp only [srmOk, List.length_nil, Nat.add_zero] at hs2
      simp only [bytesMatchOpcodes] at hm1
      cases hr : readByteAt? bytes off₀ with
      | none => simp [hr] at hs2
      | some b =>
        simp only [hr, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hm1 hs2
        rcases hm1 with ⟨hb1, _⟩; subst hb1; simp [opcodesCompat]; exact hs2
  | off₀, b1 :: r1, b2 :: r2, srm1, srm2, hm1, hs1, hm2, hs2 => by
    simp only [bytesMatchOpcodes] at hm1 hm2
    cases hr : readByteAt? bytes off₀ with
    | none => simp [hr] at hm1
    | some b =>
      simp only [hr, Bool.and_eq_true, beq_iff_eq] at hm1 hm2
      have hbeq : b1 = b2 := hm1.1.trans hm2.1.symm; subst hbeq
      simp only [opcodesCompat, beq_self_eq_true, Bool.true_and]
      exact opcodesCompat_of_matches bytes (off₀ + 1) r1 r2 srm1 srm2 hm1.2
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm r1.length 1] using hs1)
        hm2.2
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm r2.length 1] using hs2)

private theorem optCompat_of_all_eq {α : Type} [BEq α] [LawfulBEq α]
    {o1 o2 : Option α} {x : α}
    (h1 : o1.all (· == x) = true) (h2 : o2.all (· == x) = true) :
    optCompat o1 o2 = true := by
  cases o1 <;> cases o2 <;> simp_all [optCompat]

private theorem mod_reg_all_of_match (bytes : ByteArray) (pos : Nat)
    (modIs3? : Option Bool) (regFixed? : Option Nat)
    (h : (match modIs3?, regFixed? with
      | none, none => true
      | m?, r? => match readByteAt? bytes pos with
        | some b => Option.all (fun x => x == (b.toNat / 64 == 3)) m? &&
                    Option.all (fun x => x == b.toNat / 8 % 8) r?
        | none => false) = true) :
    modIs3?.all (· == (match readByteAt? bytes pos with
      | some b => (b.toNat / 64 == 3) | none => false)) = true ∧
    regFixed?.all (· == (match readByteAt? bytes pos with
      | some b => ((b.toNat / 8) % 8) | none => 9)) = true := by
  cases hm : modIs3? <;> cases hr : regFixed?
  · simp
  all_goals
    cases hrb : readByteAt? bytes pos with
    | none => simp [hm, hr, hrb] at h
    | some b => simp only [hm, hr, hrb, Bool.and_eq_true] at h; simp [h]

public theorem descsCompat_of_matches {d₁ d₂ : XedFormDesc} {isVex : Bool} {mp : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray} {off₀ : Nat}
    (h1 : descMatchesPrefix d₁ isVex mp env₁ bytes off₀ = true)
    (h2 : descMatchesPrefix d₂ isVex mp env₁ bytes off₀ = true) :
    descsCompat d₁ d₂ = true := by
  unfold descMatchesPrefix at h1 h2
  simp only [Bool.and_eq_true] at h1 h2
  rcases h1 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1_vis, h1_mp⟩, h1_66⟩, h1_f3⟩, h1_rep0⟩, h1_rw⟩, h1_vpp⟩,
    h1_vl⟩, h1_novsr⟩, h1_opc⟩, h1_srm⟩, h1_mod⟩
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2_vis, h2_mp⟩, h2_66⟩, h2_f3⟩, h2_rep0⟩, h2_rw⟩, h2_vpp⟩,
    h2_vl⟩, h2_novsr⟩, h2_opc⟩, h2_srm⟩, h2_mod⟩
  unfold descsCompat
  have hvis : d₁.key.isVex = d₂.key.isVex :=
    (beq_iff_eq.mp h1_vis).trans (beq_iff_eq.mp h2_vis).symm
  have hmp : d₁.mapNo = d₂.mapNo := (beq_iff_eq.mp h1_mp).trans (beq_iff_eq.mp h2_mp).symm
  have hf3 : (if (d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
      (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass) then false else true) = true := by
    by_cases hbad : ((d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
        (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass)) = true
    · exfalso; simp only [Bool.or_eq_true, Bool.and_eq_true] at hbad
      rcases hbad with ⟨hf, hic⟩ | ⟨hf, hic⟩
      · simp [hf] at h1_f3; simp [hic] at h2_rep0; omega
      · simp [hf] at h2_f3; simp [hic] at h1_rep0; omega
    · simp [hbad]
  have hvpp : (!d₁.key.isVex || d₁.key.vexPp == d₂.key.vexPp) = true := by
    cases hv1 : d₁.key.isVex
    · rfl
    · have hv2 : d₂.key.isVex = true := hvis ▸ hv1
      have hisV : isVex = true := (beq_iff_eq.mp h1_vis) ▸ hv1; subst hisV
      simp [hv1] at h1_vpp; simp [hv2] at h2_vpp; simp [h1_vpp, h2_vpp]
  have hvl : (!d₁.key.isVex || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) = true := by
    cases hv1 : d₁.key.isVex
    · rfl
    · have hv2 : d₂.key.isVex = true := hvis ▸ hv1
      simp only [hv1, ↓reduceIte, beq_iff_eq] at h1_vl
      simp only [hv2, ↓reduceIte, beq_iff_eq] at h2_vl
      cases hy1 : rolesUseYmm d₁.roles <;> cases hy2 : rolesUseYmm d₂.roles <;>
        simp [hy1] at h1_vl <;> simp [hy2] at h2_vl <;> first | rfl | omega
  have hopc := opcodesCompat_of_matches bytes off₀ d₁.key.opcodes d₂.key.opcodes
    d₁.key.srmBase? d₂.key.srmBase? h1_opc h1_srm h2_opc h2_srm
  have hmod : (if (d₁.key.opcodes.length == d₂.key.opcodes.length) &&
      d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone then
      optCompat d₁.key.modIs3? d₂.key.modIs3? && optCompat d₁.key.regFixed? d₂.key.regFixed?
    else true) = true := by
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hm1' := mod_reg_all_of_match bytes (off₀ + d₁.key.opcodes.length)
        d₁.key.modIs3? d₁.key.regFixed? h1_mod
      have hm2' := mod_reg_all_of_match bytes (off₀ + d₁.key.opcodes.length)
        d₂.key.modIs3? d₂.key.regFixed? (hc.1.1 ▸ h2_mod)
      simp [optCompat_of_all_eq hm1'.1 hm2'.1, optCompat_of_all_eq hm1'.2 hm2'.2]
    · rfl
  rw [hvpp, hvl]
  simp only [hvis, hmp, optCompat_of_all_eq h1_66 h2_66, hf3,
    optCompat_of_all_eq h1_rw h2_rw, hopc, hmod, beq_self_eq_true, Bool.true_and]

/-! ## 6. No-Bare-Relative-Label Predicates -/

/-- True iff `c` is not a bare `.label _` (used for `.rel` and RIP-relative `AddrExpr`s). -/
@[expose] public def noBareRelLabelConst : ConstExpr → Bool
  | .label _ => false
  | _ => true

/-- True iff `a` does not combine `some .rip` with a bare `.label _` displacement. -/
@[expose] public def noBareRelLabelAddr (a : AddrExpr) : Bool :=
  match a.base with
  | some .rip => noBareRelLabelConst a.disp
  | _ => true

/-- True iff `rm` has no bare RIP-relative `.label _`. -/
@[expose] public def noBareRelLabelRm {w : Width} : RegOrMem w → Bool
  | .reg _ => true
  | .mem a => noBareRelLabelAddr a

/-- True iff `opd` has no bare RIP-relative `.label _`. -/
@[expose] public def noBareRelLabelOpd {w : Width} : Operand w → Bool
  | .regOrMem rm => noBareRelLabelRm rm
  | .imm _ => true

/-- True iff `op` uses no bare `.label _` in `.jmp (.rel _)`, `.call (.rel _)`, or RIP-relative
addresses. -/
@[expose] public def noBareRelLabelOp {w : Width} : Operation w → Bool
  | .mov d s => noBareRelLabelRm d && noBareRelLabelOpd s
  | .movsx d s | .movzx d s => noBareRelLabelRm d && noBareRelLabelRm s
  | .push s => noBareRelLabelOpd s
  | .pop d | .setcc _ d | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d
  | .inc d | .dec d | .rol d _ | .ror d _ | .shl d _ | .shr d _ | .sar d _
  | .shld d _ _ | .shrd d _ _ | .rcl d _ | .rcr d _ => noBareRelLabelRm d
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .popcnt _ s | .tzcnt _ s | .lzcnt _ s
  | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ | .rorx _ s _ | .mulx _ _ s =>
    noBareRelLabelRm s
  | .lea _ a => noBareRelLabelAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s
  | .or d s | .xor d s => noBareRelLabelRm d && noBareRelLabelOpd s
  | .imul dst s1 s2 =>
    (match dst with | some d => noBareRelLabelRm d | none => true) &&
    noBareRelLabelRm s1 && noBareRelLabelOpd s2
  | .jmp (.rel c) | .call (.rel c) => noBareRelLabelConst c
  | .jmp (.mem a) | .call (.mem a) => noBareRelLabelAddr a
  | _ => true

@[expose] public def noBareRelLabelAvxRm {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx _ => true
  | .mem a => noBareRelLabelAddr a

/-- True iff `ins` has no bare `.label _` in `.jmp (.rel _)`, `.call (.rel _)`, or RIP-relative
memory operands, and is not an MXCSR-unsafe SSE FP arithmetic instruction (`addps`/`subps`). -/
@[expose] public def noBareRelLabelInstr : _root_.Instr → Bool
  | .regular _ _ op => noBareRelLabelOp op
  | .avx _ _ (.addps _ _) | .avx _ _ (.subps _ _) => false
  | .avx _ _ (.movups d s) | .avx _ _ (.movaps d s) | .avx _ _ (.movdqu d s)
  | .avx _ _ (.movdqa d s) | .avx _ _ (.paddd d s) | .avx _ _ (.pshufb d s)
  | .avx _ _ (.sha256rnds2 d s) | .avx _ _ (.sha256msg1 d s) | .avx _ _ (.sha256msg2 d s)
  | .avx _ _ (.pshufd d s _) | .avx _ _ (.palignr d s _) | .avx _ _ (.pblendw d s _)
  | .avx _ _ (.vmovups d s) | .avx _ _ (.vmovdqu d s) | .avx _ _ (.vpsrld d s _) =>
    noBareRelLabelAvxRm d && noBareRelLabelAvxRm s
  | .avx _ _ (.vpaddd d s1 s2) =>
    noBareRelLabelAvxRm d && noBareRelLabelAvxRm s1 && noBareRelLabelAvxRm s2
  | .avx _ _ (.vmovIn _ _ s) => noBareRelLabelRm s
  | .avx _ _ (.vmovOut _ d _) => noBareRelLabelRm d
  | .avx _ _ _ => true

/-- True iff no instruction in `prog` uses bare `.label _` in `.jmp`/`.call`/RIP-relative ops. -/
@[expose] public def noBareRelLabelProg (prog : _root_.Program) : Bool :=
  prog.all fun
    | .instr ins => noBareRelLabelInstr ins
    | _ => true

public theorem noBareRelLabelProg_append (a b : _root_.Program) :
    noBareRelLabelProg (a ++ b) = (noBareRelLabelProg a && noBareRelLabelProg b) :=
  List.all_append

/-- `noBareRelLabelProg` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem noBareRelLabelProg_flatten :
    ∀ {chunks : List _root_.Program},
      (∀ ds ∈ chunks, noBareRelLabelProg ds = true) →
      noBareRelLabelProg chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, noBareRelLabelProg_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      noBareRelLabelProg_flatten fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

public theorem noBareRelLabelInstr_of_mem {prog : _root_.Program} {ins : _root_.Instr}
    (hprog : noBareRelLabelProg prog = true) (hmem : Kraken.Directive.instr ins ∈ prog) :
    noBareRelLabelInstr ins = true :=
  (List.all_eq_true.mp hprog) (.instr ins) hmem

public theorem noBareRelLabelInstr_of_getElem? {prog : _root_.Program} {i : Nat}
    {ins : _root_.Instr} (hprog : noBareRelLabelProg prog = true)
    (hi : prog[i]? = some (.instr ins)) :
    noBareRelLabelInstr ins = true :=
  noBareRelLabelInstr_of_mem hprog (List.mem_of_getElem? hi)

end LeanQbe.T.Amd64.Native
