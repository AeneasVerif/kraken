module

public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
import LeanQbe.T.Amd64.AsmV2.PacketSound

/-!
# x86-64 Byte-Fetching Decoder & XED Prefix Matching
(`LeanQbe.T.Amd64.Native.ByteSemDecode`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`)
constructive x86-64 XED decoder (`decodeXed?`, `decodeXed?_sound`) and pattern/prefix invariant
`matchPatToks_scanPatToks_prefix`, re-exporting coverage (`chunkCov0..17`) and disjointness
(`chunkDisj0..17`) from `LeanQbe.T.Amd64.Native.ByteSemDecodeCov`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Kraken
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2

/-! ## 1. Constructive XED Decoder -/

/-- Constructive XED decoder over all `409` 64-bit forms of `xedSubsetBlocks`. -/
@[expose] public def decodeXed? (bytes : ByteArray) : Option XedDecodedInst :=
  match evalSpinePrefix bytes with
  | none => none
  | some (sp, mp, env₁, off₀) =>
    match allRuleEntries.find? (fun e => descMatchesPrefix e.desc sp mp env₁ bytes off₀) with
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
        (fun e => descMatchesPrefix e.desc sp mp env₁ bytes off₀) with
    | none => rw [hf] at h; cases h
    | some e =>
      rw [hf] at h
      exact decodeWithForm_sound h

/-! ## 2. Prefix-Preservation & Pattern/Scan Invariant -/

private theorem resetRex_preserves (env : FieldEnv) {k : String}
    (hk : k ∉ ["REX", "REXW", "REXR", "REXX", "REXB"]) :
    (resetRex env).get k = env.get k := by
  dsimp only [resetRex]
  by_cases hr : (env.get "REX" == 0) = true
  · rw [ite_eq_left hr]
  · rw [ite_eq_right hr]
    repeat rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]

private theorem stepLegacyPrefix_spec {env env' : FieldEnv} {b : UInt8}
    (hs : stepLegacyPrefix env b = some env') :
    let n := b.toNat
    (n = 0x66 ∧ env' = (((resetRex env).set "OSZ" 1).set "PREFIX66" 1)) ∨
    (n = 0x67 ∧ env' = ((resetRex env).set "ASZ" 1)) ∨
    (n = 0xF0 ∧ env' = ((resetRex env).set "LOCK" 1)) ∨
    (n = 0xF2 ∧ env' = ((resetRex env).set "REP" 2)) ∨
    (n = 0xF3 ∧ env' = ((resetRex env).set "REP" 3)) ∨
    (n = 0x2E ∧ env' = ((resetRex env).set "HINT" 1)) ∨
    (n = 0x3E ∧ env' = ((resetRex env).set "HINT" 2)) ∨
    ((n = 0x26 ∨ n = 0x36) ∧ env' = resetRex env) ∨
    (n = 0x64 ∧ env' = ((resetRex env).set "SEG_OVD" 4)) ∨
    (n = 0x65 ∧ env' = ((resetRex env).set "SEG_OVD" 5)) ∨
    (0x40 ≤ n ∧ n ≤ 0x4F ∧
      let e1 := (((env.set "REX" 1).set "REXW" ((n / 8) % 2)).set "REXR" ((n / 4) % 2))
      env' = (((e1.set "REXX" ((n / 2) % 2)).set "REXB" (n % 2)))) := by
  dsimp only [stepLegacyPrefix] at hs
  generalize b.toNat = n at hs ⊢
  by_cases h1 : n = 102; · rw [h1] at hs ⊢; cases hs; exact Or.inl ⟨rfl, rfl⟩
  by_cases h2 : n = 103; · rw [h2] at hs ⊢; cases hs; simp
  by_cases h3 : n = 240; · rw [h3] at hs ⊢; cases hs; simp
  by_cases h4 : n = 242; · rw [h4] at hs ⊢; cases hs; simp
  by_cases h5 : n = 243; · rw [h5] at hs ⊢; cases hs; simp
  by_cases h6 : n = 46;  · rw [h6] at hs ⊢; cases hs; simp
  by_cases h7 : n = 62;  · rw [h7] at hs ⊢; cases hs; simp
  by_cases h8 : n = 38;  · rw [h8] at hs ⊢; cases hs; simp
  by_cases h9 : n = 54;  · rw [h9] at hs ⊢; cases hs; simp
  by_cases h10 : n = 100; · rw [h10] at hs ⊢; cases hs; simp
  by_cases h11 : n = 101; · rw [h11] at hs ⊢; cases hs; simp
  unfold stepLegacyPrefix.match_1 at hs
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
    dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8,
    dite_eq_right h9, dite_eq_right h10, dite_eq_right h11] at hs
  by_cases hr : (decide (64 ≤ n) && decide (n ≤ 79)) = true
  · rw [ite_eq_left hr] at hs; injection hs with he; subst he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    simp [hr]
  · rw [ite_eq_right hr] at hs; cases hs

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
        rcases stepLegacyPrefix_spec hs with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
          ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> (
          subst h
          repeat rw [FieldEnv.get_set_ne _ (fun he => by subst he; exact hk (by decide))]
          try exact resetRex_preserves env hkr
          try rfl)

private theorem setLong64Sizes_get_ne (env : FieldEnv) {k : String}
    (hk : k ∉ ["EASZ", "EOSZ", "SMODE"]) :
    (setLong64Sizes env).get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  unfold setLong64Sizes; simp [FieldEnv.get_set_ne, hk]

public theorem evalSpinePrefix_mode_rex2 {bytes : ByteArray} {sp : XedSpace} {mp off₀ : Nat}
    {env₁ : FieldEnv} (h : evalSpinePrefix bytes = some (sp, mp, env₁, off₀)) :
    env₁.get "MODE" = 2 ∧ env₁.get "REX2" = 0 := by
  dsimp only [evalSpinePrefix] at h
  cases hres : scanLegacyPrefixes bytes 0
      (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14 with
  | mk res1 res2 =>
    rw [hres] at h
    dsimp only at h
    have hscanM : res1.get "MODE" = 2 := by
      have hp := scanLegacyPrefixes_preserves bytes 0
        (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14 (k := "MODE") (by decide)
      rw [hres] at hp
      dsimp only at hp
      rw [hp]
      simp [FieldEnv.get_set_ne, FieldEnv.get_set_eq]
    have hscanR : res1.get "REX2" = 0 := by
      have hp := scanLegacyPrefixes_preserves bytes 0
        (((FieldEnv.empty.set "MODE" 2).set "LZCNT" 1).set "TZCNT" 1) 14 (k := "REX2") (by decide)
      rw [hres] at hp
      dsimp only at hp
      rw [hp]
      simp [FieldEnv.get_set_ne, FieldEnv.get_empty]
    cases hb : readByteAt? bytes res2 with
    | none => rw [hb] at h; cases h
    | some b =>
      rw [hb] at h; dsimp only at h
      by_cases hc4 : (b == (0xC4 : UInt8) &&
          !(res1.get "PREFIX66" != 0 || res1.get "OSZ" != 0 ||
            res1.get "REP" != 0 || res1.get "LOCK" != 0 || res1.get "REX" != 0)) = true
      · rw [ite_eq_left hc4] at h
        cases hp1 : readByteAt? bytes (res2 + 1) with
        | none => rw [hp1] at h; cases h
        | some p1 =>
          cases hp2 : readByteAt? bytes (res2 + 2) with
          | none => rw [hp1, hp2] at h; cases h
          | some p2 =>
            rw [hp1, hp2] at h
            have hP := Prod.mk.inj (Option.some.inj h)
            rcases hP with ⟨_, _, rfl, _⟩
            refine ⟨?_, ?_⟩ <;> (
              unfold decodeVex3; rw [setLong64Sizes_get_ne _ (by decide)]
              simp [FieldEnv.get_set_ne, hscanM, hscanR])
      · rw [ite_eq_right hc4] at h
        by_cases hc5 : (b == (0xC5 : UInt8) &&
            !(res1.get "PREFIX66" != 0 || res1.get "OSZ" != 0 ||
              res1.get "REP" != 0 || res1.get "LOCK" != 0 || res1.get "REX" != 0)) = true
        · rw [ite_eq_left hc5] at h
          cases hp1 : readByteAt? bytes (res2 + 1) with
          | none => rw [hp1] at h; cases h
          | some p1 =>
            rw [hp1] at h
            have hP := Prod.mk.inj (Option.some.inj h)
            rcases hP with ⟨_, _, rfl, _⟩
            refine ⟨?_, ?_⟩ <;> (
              unfold decodeVex2 decodeVex3; rw [setLong64Sizes_get_ne _ (by decide)]
              simp [FieldEnv.get_set_ne, hscanM, hscanR])
        · rw [ite_eq_right hc5] at h
          by_cases h62 : (b == (0x62 : UInt8) &&
              !(res1.get "PREFIX66" != 0 || res1.get "OSZ" != 0 ||
                res1.get "REP" != 0 || res1.get "LOCK" != 0 || res1.get "REX" != 0)) = true
          · rw [ite_eq_left h62] at h
            cases hp0 : readByteAt? bytes (res2 + 1) <;>
              cases hp1 : readByteAt? bytes (res2 + 2) <;>
              cases hp2 : readByteAt? bytes (res2 + 3) <;>
              rw [hp0, hp1, hp2] at h <;> try (cases h; done)
            dsimp only at h; split at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, _, rfl, _⟩
              unfold decodeEvex
              refine ⟨?_, ?_⟩
              · rw [setLong64Sizes_get_ne _ (by decide)]
                repeat (rw [FieldEnv.get_set_ne _ (by decide)])
                exact hscanM
              · rw [setLong64Sizes_get_ne _ (by decide)]
                repeat (rw [FieldEnv.get_set_ne _ (by decide)])
                exact hscanR
            · cases h
          · rw [ite_eq_right h62] at h
            cases hpm : peekLegacyMap bytes res2 with
            | none => rw [hpm] at h; cases h
            | some mp' =>
              rw [hpm] at h; dsimp only at h
              have hP := Prod.mk.inj (Option.some.inj h)
              rcases hP with ⟨_, _, rfl, _⟩
              refine ⟨?_, ?_⟩ <;> (
                rw [setLong64Sizes_get_ne _ (by decide)]
                simp [FieldEnv.get_set_ne, hscanM, hscanR])

private theorem evalModrmTail_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"])
    (h : evalModrmTail bytes off env = some (env', off')) :
    env'.get k = env.get k := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
  dsimp only [evalModrmTail] at h
  by_cases hm3 : (env.get "MOD" == 3) = true
  · rw [ite_eq_left hm3] at h; cases h; rfl
  · rw [ite_eq_right hm3] at h
    have htail : ∀ (env1 : FieldEnv) (off1 : Nat) (nd : Bool),
        env1.get k = env.get k →
        (if env.get "MOD" == 1 then
          match readUIntLE? bytes off1 1 with
          | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 8, off1 + 1)
          | none => none
        else if env.get "MOD" == 2 || nd then
          match readUIntLE? bytes off1 4 with
          | some d => some ((env1.set "DISP" d).set "DISP_WIDTH" 32, off1 + 4)
          | none => none
        else some (env1, off1)) = some (env', off') →
        env'.get k = env.get k := by
      intro env1 off1 nd he1 ht
      by_cases hm1 : (env.get "MOD" == 1) = true
      · rw [ite_eq_left hm1] at ht
        cases hd : readUIntLE? bytes off1 1 with
        | none => rw [hd] at ht; cases ht
        | some d => rw [hd] at ht; cases ht; simp [FieldEnv.get_set_ne, hk, he1]
      · rw [ite_eq_right hm1] at ht
        by_cases hm2 : (env.get "MOD" == 2 || nd) = true
        · rw [ite_eq_left hm2] at ht
          cases hd : readUIntLE? bytes off1 4 with
          | none => rw [hd] at ht; cases ht
          | some d => rw [hd] at ht; cases ht; simp [FieldEnv.get_set_ne, hk, he1]
        · rw [ite_eq_right hm2] at ht; cases ht; exact he1
    by_cases hrm4 : (env.get "RM" == 4) = true
    · rw [ite_eq_left hrm4] at h
      cases hsb : readByteAt? bytes off with
      | none => rw [hsb] at h; cases h
      | some sib =>
        rw [hsb] at h; dsimp only at h
        exact htail _ _ _ (by simp [FieldEnv.get_set_ne, hk]) h
    · rw [ite_eq_right hrm4] at h; dsimp only at h
      exact htail _ _ _ rfl h

private theorem evalPatternNt_preserves_gen (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat} {k : String}
    (hk1 : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "UIMM0", "IMM_WIDTH", "ELEMENT_SIZE", "NELEM"])
    (hkOsz : k ≠ "OSZ" ∨ (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
      nm == "REFINING66" || nm == "IGNORE66") = false)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get k = env.get k := by
  have hkMod : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH"] :=
    fun hm => hk1 (by rcases List.mem_cons.mp hm with rfl | hm <;> simp_all)
  have hkDf64 : k ≠ "DF64" := fun he => by subst he; exact hk1 (by decide)
  have hkEosz : k ≠ "EOSZ" := fun he => by subst he; exact hk1 (by decide)
  have hkUimm0 : k ≠ "UIMM0" := fun he => by subst he; exact hk1 (by decide)
  have hkImmW : k ≠ "IMM_WIDTH" := fun he => by subst he; exact hk1 (by decide)
  have hkDisp : k ≠ "DISP" := fun he => by subst he; exact hk1 (by decide)
  have hkDispW : k ≠ "DISP_WIDTH" := fun he => by subst he; exact hk1 (by decide)
  have hkEs : k ≠ "ELEMENT_SIZE" := fun he => by subst he; exact hk1 (by decide)
  have hkNe : k ≠ "NELEM" := fun he => by subst he; exact hk1 (by decide)
  have hnoOsz : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
      nm == "REFINING66" || nm == "IGNORE66") = true → k ≠ "OSZ" := fun ht =>
    hkOsz.elim id fun hf => by rw [ht] at hf; cases hf
  by_cases h1 : nm = "MODRM"
  · subst h1; exact evalModrmTail_preserves bytes off env hkMod h
  by_cases h2 : nm = "DF64"
  · subst h2; cases h; rw [FieldEnv.get_set_ne _ hkEosz, FieldEnv.get_set_ne _ hkDf64]
  by_cases h3 : nm = "FORCE64"
  · subst h3; have hne := hnoOsz rfl; cases h
    rw [FieldEnv.get_set_ne _ hne, FieldEnv.get_set_ne _ hkEosz]
  by_cases h4 : nm = "IMMUNE66_LOOP64"
  · subst h4; have hne := hnoOsz rfl; cases h
    rw [FieldEnv.get_set_ne _ hne, FieldEnv.get_set_ne _ hkEosz]
  by_cases h5 : nm = "IMMUNE66"
  · subst h5; have hne := hnoOsz rfl
    dsimp only [evalPatternNt] at h
    by_cases hc : (env.get "REP" != 0 && env.get "OSZ" != 0) = true
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; cases h
      rw [FieldEnv.get_set_ne _ hne, FieldEnv.get_set_ne _ hkEosz]
  by_cases h6 : nm = "REFINING66"
  · subst h6; have hne := hnoOsz rfl; cases h
    rw [FieldEnv.get_set_ne _ hne, FieldEnv.get_set_ne _ hkEosz]
  by_cases h7 : nm = "IGNORE66"
  · subst h7; have hne := hnoOsz rfl; cases h
    rw [FieldEnv.get_set_ne _ hne, FieldEnv.get_set_ne _ hkEosz]
  by_cases h8 : nm = "ONE"
  · subst h8; cases h; exact FieldEnv.get_set_ne _ hkUimm0 _
  by_cases h9 : nm = "SIMM8"
  · subst h9; rcases Option.map_eq_some_iff.mp h with ⟨_, _, hv⟩; cases hv
    rw [FieldEnv.get_set_ne _ hkImmW, FieldEnv.get_set_ne _ hkUimm0]
  by_cases h10 : nm = "UIMM8"
  · subst h10; rcases Option.map_eq_some_iff.mp h with ⟨_, _, hv⟩; cases hv
    rw [FieldEnv.get_set_ne _ hkImmW, FieldEnv.get_set_ne _ hkUimm0]
  by_cases h11 : nm = "SIMMz"
  · subst h11; rcases Option.map_eq_some_iff.mp h with ⟨_, _, hv⟩; cases hv
    rw [FieldEnv.get_set_ne _ hkImmW, FieldEnv.get_set_ne _ hkUimm0]
  by_cases h12 : nm = "UIMMv"
  · subst h12; rcases Option.map_eq_some_iff.mp h with ⟨_, _, hv⟩; cases hv
    rw [FieldEnv.get_set_ne _ hkImmW, FieldEnv.get_set_ne _ hkUimm0]
  by_cases h13 : nm = "BRDISP8"
  · subst h13; rcases Option.map_eq_some_iff.mp h with ⟨_, _, hv⟩; cases hv
    rw [FieldEnv.get_set_ne _ hkDispW, FieldEnv.get_set_ne _ hkDisp]
  by_cases h14 : nm = "BRDISP32"
  · subst h14; rcases Option.map_eq_some_iff.mp h with ⟨_, _, hv⟩; cases hv
    rw [FieldEnv.get_set_ne _ hkDispW, FieldEnv.get_set_ne _ hkDisp]
  by_cases h15 : nm = "BRANCH_HINT"
  · subst h15; cases h; rfl
  by_cases h16 : nm = "CET_NO_TRACK"
  · subst h16; cases h; rfl
  by_cases h17 : nm = "REMOVE_SEGMENT"
  · subst h17; cases h; rfl
  by_cases h18 : nm = "ESIZE_32_BITS"
  · subst h18; cases h; exact FieldEnv.get_set_ne _ hkEs 32
  by_cases h19 : nm = "ESIZE_64_BITS"
  · subst h19; cases h; exact FieldEnv.get_set_ne _ hkEs 64
  by_cases h20 : nm = "NELEM_FULL"
  · subst h20
    cases hvl : (env.get "VL" == 2) <;> simp [evalPatternNt, hvl] at h
    rcases h with ⟨rfl, rfl⟩; exact FieldEnv.get_set_ne _ hkNe _
  by_cases h21 : nm = "NELEM_FULLMEM"
  · subst h21
    cases hvl : (env.get "VL" == 2) <;> simp [evalPatternNt, hvl] at h
    rcases h with ⟨rfl, rfl⟩; exact FieldEnv.get_set_ne _ hkNe _
  by_cases h22 : nm = "NELEM_ONE"
  · subst h22; cases h; exact FieldEnv.get_set_ne _ hkNe 1
  by_cases h23 : nm = "NELEM_TUPLE4"
  · subst h23; cases h; exact FieldEnv.get_set_ne _ hkNe 4
  dsimp only [evalPatternNt] at h; unfold evalPatternNt.match_1 at h
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
    dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8,
    dite_eq_right h9, dite_eq_right h10, dite_eq_right h11, dite_eq_right h12,
    dite_eq_right h13, dite_eq_right h14, dite_eq_right h15, dite_eq_right h16,
    dite_eq_right h17, dite_eq_right h18, dite_eq_right h19, dite_eq_right h20,
    dite_eq_right h21, dite_eq_right h22, dite_eq_right h23] at h
  cases h

public theorem evalPatternNt_preserves (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat} {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH", "ELEMENT_SIZE", "NELEM"])
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get k = env.get k :=
  evalPatternNt_preserves_gen bytes off env nm
    (fun hm => hk (by rcases List.mem_cons.mp hm with rfl | hm <;> simp_all))
    (Or.inl fun he => hk (by subst he; decide)) h

private theorem evalPatternNt_preserves_osz (bytes : ByteArray) (off : Nat) (env : FieldEnv)
    (nm : String) {env' : FieldEnv} {off' : Nat}
    (hnm : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66") = false)
    (h : evalPatternNt bytes off env nm = some (env', off')) :
    env'.get "OSZ" = env.get "OSZ" :=
  evalPatternNt_preserves_gen bytes off env nm (by decide) (Or.inr hnm) h

private theorem matchPatToks_preserves (bytes : ByteArray) {k : String}
    (hk : k ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH", "ELEMENT_SIZE", "NELEM"]) :
    ∀ (toks : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      (∀ t ∈ toks, match t with | .capture fld _ => fld ≠ k | _ => true) →
      matchPatToks bytes toks env off buf = some (env', off') →
      env'.get k = env.get k
  | [], env, off, buf, env', off', _, h => by
    dsimp only [matchPatToks] at h
    cases he : buf.isEmpty with
    | false => rw [he] at h; cases h
    | true => rw [he] at h; cases h; rfl
  | tok :: rest, env, off, buf, env', off', hsafe, h => by
    have ht := hsafe tok List.mem_cons_self
    have hr : ∀ t ∈ rest, match t with | .capture fld _ => fld ≠ k | _ => true :=
      fun t hm => hsafe t (List.mem_cons_of_mem _ hm)
    cases tok with
    | bits bs =>
      dsimp only [matchPatToks] at h
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at h; cases h
      | some r1 =>
        rw [htk] at h; dsimp only at h
        cases hm : matchBitVals bs r1.1 with
        | none => rw [hm] at h; cases h
        | some _ => rw [hm] at h; exact matchPatToks_preserves bytes hk rest env r1.2.1 r1.2.2 hr h
    | capture fld bs =>
      dsimp only [matchPatToks] at h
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
      dsimp only [matchPatToks] at h
      cases hge : evalGuard env fld op v with
      | false => rw [hge] at h; cases h
      | true =>
        rw [hge, ite_eq_left rfl] at h
        exact matchPatToks_preserves bytes hk rest env off buf hr h
    | nt nm =>
      dsimp only [matchPatToks] at h
      cases hne : buf.isEmpty with
      | false => rw [hne] at h; cases h
      | true =>
        rw [hne] at h
        rw [ite_eq_right (by decide)] at h
        cases he : evalPatternNt bytes off env nm with
        | none => rw [he] at h; cases h
        | some r1 =>
          rw [he] at h; dsimp only at h
          exact (matchPatToks_preserves bytes hk rest r1.1 r1.2 [] hr h).trans
            (evalPatternNt_preserves bytes off env nm hk he)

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
      dsimp only [noOszAfterReset]
      cases (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
          nm == "REFINING66" || nm == "IGNORE66")
      · exact noOszAfterReset_of_noOszGuard rest hr
      · exact hr
    | bits _ | capture _ _ | guard _ _ _ =>
      exact noOszAfterReset_of_noOszGuard rest hr

private theorem noOszAfterReset_tail {t : XedPatTok} {rest : List XedPatTok}
    (h : noOszAfterReset (t :: rest) = true) : noOszAfterReset rest = true := by
  cases t with
  | nt nm =>
    dsimp only [noOszAfterReset] at h
    cases hc : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
        nm == "REFINING66" || nm == "IGNORE66")
    · rw [hc] at h; exact h
    · rw [hc] at h; simp only [↓reduceIte] at h; exact noOszAfterReset_of_noOszGuard rest h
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
      dsimp only [matchPatToks]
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
      dsimp only [matchPatToks]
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
      dsimp only [matchPatToks]
      by_cases hbad : ((fld == "MODE" && op == .neq && v == 2) ||
          (fld == "REX2" && op == .eq && v == 1)) = true
      · have hgF : evalGuard env fld op v = false := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hbad
          rcases hbad with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
          · simp [evalGuard, hmode]
          · simp [evalGuard, hrex2]
        rw [hgF]; rfl
      · have hnot : tokIsNon64OrRex2 (.guard fld op v) = false :=
          Bool.eq_false_iff.mpr hbad
        rw [hnot] at hany
        have hanyR : rest.any tokIsNon64OrRex2 = true := by
          rcases hany with h | hr; · cases h
          exact hr
        cases hev : evalGuard env fld op v with
        | false => rfl
        | true =>
          rw [ite_eq_left rfl]
          exact matchPatToks_non64_false bytes rest env off buf hsafeR hmode hrex2 hanyR
    | nt nm =>
      have hanyR : rest.any tokIsNon64OrRex2 = true := by
        rcases hany with hbad | hr; · cases hbad
        exact hr
      dsimp only [matchPatToks]
      cases buf.isEmpty
      · rfl
      · rw [ite_eq_right (by decide)]
        cases he : evalPatternNt bytes off env nm with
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
  | [], [], _, _, _, hk, hv =>
    ⟨rfl, (Option.some.inj hv).symm.trans (Option.some.inj hk)⟩
  | [], _ :: _, _, _, _, _, hv => by cases hv
  | x :: _, [], _, _, _, _, hv => by cases x <;> dsimp only [matchBitVals.go] at hv <;> cases hv
  | .b0 :: ps, false :: bs, acc, k, v, hk, hv => by
    dsimp only [bitsToNatAux] at hk; dsimp only [matchBitVals.go] at hv
    obtain ⟨hb, he⟩ := matchBitVals_go_bitsToNatAux_eq ps bs (acc * 2) k v hk hv
    exact ⟨by simp [hb], he⟩
  | .b0 :: _, true :: _, _, _, _, _, hv => by dsimp only [matchBitVals.go] at hv; cases hv
  | .b1 :: _, false :: _, _, _, _, _, hv => by dsimp only [matchBitVals.go] at hv; cases hv
  | .b1 :: ps, true :: bs, acc, k, v, hk, hv => by
    dsimp only [bitsToNatAux] at hk; dsimp only [matchBitVals.go] at hv
    obtain ⟨hb, he⟩ := matchBitVals_go_bitsToNatAux_eq ps bs (acc * 2 + 1) k v hk hv
    exact ⟨by simp [hb], he⟩
  | .wild :: _, _, _, _, _, hk, _ => by dsimp only [bitsToNatAux] at hk; cases hk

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
  | [], acc, n, h => by dsimp only [bitsToNatAux] at h; injection h with h; subst h; simp
  | .b0 :: rest, acc, n, h => by
    dsimp only [bitsToNatAux] at h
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
    dsimp only [bitsToNatAux] at h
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
  | .wild :: _, _, _, h => by dsimp only [bitsToNatAux] at h; cases h

private theorem matchBitVals_bits5_eq {bs : List XedBitVal} {hi v : Nat} {bits5 : List Bool}
    (h5 : bits5ToNat? bs = some hi) (_hlen : bits5.length = 5)
    (hm : matchBitVals bs bits5 = some v) : v = hi := by
  dsimp only [bits5ToNat?] at h5
  cases hl : (bs.length == 5) with
  | false => rw [hl] at h5; cases h5
  | true =>
    simp only [hl, ↓reduceIte] at h5
    exact (matchBitVals_go_bitsToNatAux_eq bs bits5 0 hi v h5 hm).2

private theorem parseRegPat?_len {rp : List XedBitVal} {rf : Option Nat}
    (hrp : parseRegPat? rp = some rf) : rp.length = 3 := by
  dsimp only [parseRegPat?] at hrp
  by_cases hw : (rp == [.wild, .wild, .wild]) = true
  · rw [beq_iff_eq.mp hw]; rfl
  · rw [ite_eq_right hw] at hrp
    by_cases h3 : (rp.length == 3) = true
    · exact beq_iff_eq.mp h3
    · rw [ite_eq_right h3] at hrp; cases hrp

private theorem matchBitVals_regPat_eq {rp : List XedBitVal} {rf : Option Nat}
    {bits3 : List Bool} {v : Nat} (hrp : parseRegPat? rp = some rf)
    (_hlen : bits3.length = 3) (hm : matchBitVals rp bits3 = some v) :
    rf.all (· == v) = true := by
  dsimp only [parseRegPat?] at hrp
  by_cases hw : (rp == [.wild, .wild, .wild]) = true
  · rw [ite_eq_left hw] at hrp; cases hrp; rfl
  · rw [ite_eq_right hw] at hrp
    by_cases h3 : (rp.length == 3) = true
    · rw [ite_eq_left h3, Option.map_eq_some_iff] at hrp
      rcases hrp with ⟨n, hn, rfl⟩
      have heq := (matchBitVals_go_bitsToNatAux_eq rp bits3 0 n v hn hm).2
      simp [heq]
    · rw [ite_eq_right h3] at hrp; cases hrp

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
    dsimp only [List.length_nil] at h2; rw [Nat.add_zero] at h2
    dsimp only [List.nil_append, bytesMatchOpcodes]
    rw [h2]; dsimp only; rw [beq_self_eq_true]; rfl
  | cons x xs ih =>
    dsimp only [List.cons_append, bytesMatchOpcodes] at h1 ⊢
    cases hr : readByteAt? bytes off₀ with
    | none => rw [hr] at h1; cases h1
    | some b' =>
      rw [hr] at h1; dsimp only at h1 ⊢
      obtain ⟨hx, hxs⟩ := Bool.and_eq_true _ _ |>.mp h1
      refine Bool.and_eq_true _ _ |>.mpr ⟨hx, ?_⟩
      have h2' : readByteAt? bytes ((off₀ + 1) + xs.length) = some b := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length] using h2
      exact ih (off₀ + 1) hxs h2'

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

private theorem applyGuardState_spec {st st' : PatScanState} {fld : String}
    {op : XedGuardOp} {v : Nat} (hg : applyGuardState st fld op v = some st') :
    st'.opcodes = st.opcodes ∧ st'.srmBase? = st.srmBase? ∧
    st'.modIs3? = st.modIs3? ∧ st'.regFixed? = st.regFixed? ∧
    st'.seenModrmNt = st.seenModrmNt ∧ st'.immShape = st.immShape ∧
    (st'.req66? = st.req66? ∨ (fld = "OSZ" ∧ op = .eq ∧
      ((v = 1 ∧ st'.req66? = some true) ∨ (v = 0 ∧ st'.req66? = some false)))) ∧
    (st'.reqF3 = st.reqF3 ∨ (fld = "REP" ∧ op = .eq ∧ v = 3 ∧ st'.reqF3 = true)) ∧
    (st'.seenRep0 = st.seenRep0 ∨ (fld = "REP" ∧ op = .eq ∧ v = 0 ∧ st'.seenRep0 = true)) ∧
    (st'.reqRexW? = st.reqRexW? ∨ (fld = "REXW" ∧ op = .eq ∧
      ((v = 0 ∧ st'.reqRexW? = some false) ∨ (v = 1 ∧ st'.reqRexW? = some true)))) ∧
    ((st'.seenVexPp = st.seenVexPp ∧ st'.vexPp = st.vexPp) ∨
      (fld = "VEX_PREFIX" ∧ op = .eq ∧ st'.seenVexPp = true ∧ st'.vexPp = v)) ∧
    ((st'.seenVexVl = st.seenVexVl ∧ st'.vexVl = st.vexVl) ∨
      (fld = "VL" ∧ op = .eq ∧ st'.seenVexVl = true ∧ st'.vexVl = v)) := by
  by_cases h1 : fld = "MODE"
  · subst h1; cases op
    · by_cases hv : v = 2
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h2 : fld = "REX2"
  · subst h2; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h3 : fld = "LOCK"
  · subst h3; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h4 : fld = "LZCNT"
  · subst h4; cases op
    · by_cases hv : v = 1
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h5 : fld = "TZCNT"
  · subst h5; cases op
    · by_cases hv : v = 1
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h6 : fld = "REXB4"
  · subst h6; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h7 : fld = "REXB"
  · subst h7; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h8 : fld = "OSZ"
  · subst h8; cases op
    · by_cases hv1 : v = 1
      · subst hv1
        change (if (st.seenImmune66 || st.seenRefining66 || st.req66? == some false) = true
          then none else some { st with req66? := some true }) = some st' at hg
        by_cases hc : (st.seenImmune66 || st.seenRefining66 || st.req66? == some false) = true
        · rw [ite_eq_left hc] at hg; cases hg
        · rw [ite_eq_right hc] at hg; cases hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩,
            Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hv0 : v = 0
        · subst hv0
          change (if (st.seenImmune66 || st.seenRefining66 || st.req66? == some true) = true
            then none else some { st with req66? := some false }) = some st' at hg
          by_cases hc : (st.seenImmune66 || st.seenRefining66 || st.req66? == some true) = true
          · rw [ite_eq_left hc] at hg; cases hg
          · rw [ite_eq_right hc] at hg; cases hg
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩,
              Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
          simp only [dite_eq_right hv1, dite_eq_right hv0] at hg; cases hg
    · cases hg
  by_cases h9 : fld = "REP"
  · subst h9; cases op
    · by_cases hv0 : v = 0
      · subst hv0
        change (if st.reqF3 = true then none
          else some { st with seenRep0 := true }) = some st' at hg
        by_cases hc : st.reqF3 = true
        · rw [ite_eq_left hc] at hg; cases hg
        · rw [ite_eq_right hc] at hg; cases hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl,
            Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hv3 : v = 3
        · subst hv3
          change (if (st.seenRep0 || st.reqNotF3) = true then none
            else some { st with reqF3 := true }) = some st' at hg
          by_cases hc : (st.seenRep0 || st.reqNotF3) = true
          · rw [ite_eq_left hc] at hg; cases hg
          · rw [ite_eq_right hc] at hg; cases hg
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl,
              Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl ⟨rfl, rfl⟩,
              Or.inl ⟨rfl, rfl⟩⟩
        · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
          simp only [dite_eq_right hv0, dite_eq_right hv3] at hg; cases hg
    · by_cases hv3 : v = 3
      · subst hv3
        change (if st.reqF3 = true then none
          else some { st with reqNotF3 := true }) = some st' at hg
        by_cases hc : st.reqF3 = true
        · rw [ite_eq_left hc] at hg; cases hg
        · rw [ite_eq_right hc] at hg; cases hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
            Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv3] at hg; cases hg
  by_cases h10 : fld = "REXW"
  · subst h10; cases op
    · by_cases hv0 : v = 0
      · subst hv0
        change (if (st.reqRexW? == some true) = true then none
          else some { st with reqRexW? := some false }) = some st' at hg
        by_cases hc : (st.reqRexW? == some true) = true
        · rw [ite_eq_left hc] at hg; cases hg
        · rw [ite_eq_right hc] at hg; cases hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
            Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hv1 : v = 1
        · subst hv1
          change (if (st.reqRexW? == some false) = true then none
            else some { st with reqRexW? := some true }) = some st' at hg
          by_cases hc : (st.reqRexW? == some false) = true
          · rw [ite_eq_left hc] at hg; cases hg
          · rw [ite_eq_right hc] at hg; cases hg
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
              Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
          simp only [dite_eq_right hv0, dite_eq_right hv1] at hg; cases hg
    · cases hg
  by_cases h11 : fld = "VEXVALID"
  · subst h11; cases op
    · by_cases hv1 : v = 1
      · subst hv1; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · by_cases hv2 : v = 2
        · subst hv2; cases hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
            Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
          simp only [dite_eq_right hv1, dite_eq_right hv2] at hg; cases hg
    · cases hg
  by_cases h12 : fld = "MAP"
  · subst h12; cases op
    · change (match st.reqMap? with
        | some m0 => if (v == m0) = true then some st else none
        | none => some { st with reqMap? := some v }) = some st' at hg
      cases hq : st.reqMap? with
      | none => rw [hq] at hg; cases hg
                exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
                  Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      | some m0 =>
        rw [hq] at hg; dsimp only at hg
        by_cases hm : (v == m0) = true
        · rw [ite_eq_left hm] at hg; cases hg
          exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
            Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
        · rw [ite_eq_right hm] at hg; cases hg
    · cases hg
  by_cases h13 : fld = "VEX_PREFIX"
  · subst h13; cases op
    · change (if (st.seenVexPp && st.vexPp != v) = true then none
        else some { st with seenVexPp := true, vexPp := v }) = some st' at hg
      by_cases hc : (st.seenVexPp && st.vexPp != v) = true
      · rw [ite_eq_left hc] at hg; cases hg
      · rw [ite_eq_right hc] at hg; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    · cases hg
  by_cases h14 : fld = "VL"
  · subst h14; cases op
    · change (if (v != 0 && v != 1 && v != 2 || st.seenVexVl && st.vexVl != v) = true then none
        else some { st with seenVexVl := true, vexVl := v }) = some st' at hg
      by_cases hc : (v != 0 && v != 1 && v != 2 || st.seenVexVl && st.vexVl != v) = true
      · rw [ite_eq_left hc] at hg; cases hg
      · rw [ite_eq_right hc] at hg; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · cases hg
  by_cases h15 : fld = "VEXDEST3"
  · subst h15; cases op
    · by_cases hv : v = 1
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h16 : fld = "VEXDEST210"
  · subst h16; cases op
    · by_cases hv : v = 7
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h17 : fld = "VEXDEST4"
  · subst h17; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h18 : fld = "UBIT"
  · subst h18; cases op
    · by_cases hv : v = 1
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h19 : fld = "BCRC"
  · subst h19; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  by_cases h20 : fld = "ZEROING"
  · subst h20; cases op
    · by_cases hv : v = 0
      · subst hv; cases hg
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl,
          Or.inl rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      · unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
        simp only [dite_eq_right hv] at hg; cases hg
    · cases hg
  unfold applyGuardState applyGuardState.match_3 applyGuardState._sparseCasesOn_3 at hg
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
    dite_eq_right h5, dite_eq_right h6, dite_eq_right h7, dite_eq_right h8,
    dite_eq_right h9, dite_eq_right h10, dite_eq_right h11, dite_eq_right h12,
    dite_eq_right h13, dite_eq_right h14, dite_eq_right h15, dite_eq_right h16,
    dite_eq_right h17, dite_eq_right h18, dite_eq_right h19, dite_eq_right h20] at hg
  cases op <;> cases hg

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
  rcases applyGuardState_spec hg with
    ⟨hop, hsrm, hmod, hreg, hseen, _, hosz_s, hf3_s, hr0_s, hrex_s, hvpp_s, hvl_s⟩
  refine
    { seen_nt_mod := fun hm => by rw [hmod]; exact hinv.seen_nt_mod (hseen ▸ hm)
      mod_none_reg := fun hm => by rw [hreg]; exact hinv.mod_none_reg (hmod ▸ hm)
      opcodes_ok := hop ▸ hinv.opcodes_ok
      srm_ok := fun base hsb => by rw [hop]; exact hinv.srm_ok base (hsrm ▸ hsb)
      mod_ok := fun m hm => by rw [hop, hreg]; exact hinv.mod_ok m (hmod ▸ hm)
      osz_ok := fun b hb => by
        rcases hosz_s with hsame | ⟨rfl, rfl, hcases⟩
        · exact hinv.osz_ok b (hsame ▸ hb)
        · rcases hcases with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ <;> (
            rw [hb'] at hb; cases hb; simp [← hosz rfl, hgEq])
      rep_f3 := fun hf3 => by
        rcases hf3_s with hsame | ⟨rfl, rfl, rfl, _⟩
        · exact hinv.rep_f3 (hsame ▸ hf3)
        · exact hrep ▸ hgEq
      rep_0 := fun hr0 => by
        rcases hr0_s with hsame | ⟨rfl, rfl, rfl, _⟩
        · exact hinv.rep_0 (hsame ▸ hr0)
        · exact hrep ▸ hgEq
      rexw_ok := fun b hb => by
        rcases hrex_s with hsame | ⟨rfl, rfl, hcases⟩
        · exact hinv.rexw_ok b (hsame ▸ hb)
        · rcases hcases with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ <;> (
            rw [hb'] at hb; cases hb; simp [← hrexw, hgEq])
      vexpp_ok := fun hv => by
        rcases hvpp_s with ⟨hsame1, hsame2⟩ | ⟨rfl, rfl, _, hv2⟩
        · exact hsame2 ▸ hinv.vexpp_ok (hsame1 ▸ hv)
        · rw [hv2]; exact hvpp ▸ hgEq
      vexvl_ok := fun hv => by
        rcases hvl_s with ⟨hsame1, hsame2⟩ | ⟨rfl, rfl, _, hv2⟩
        · exact hsame2 ▸ hinv.vexvl_ok (hsame1 ▸ hv)
        · rw [hv2]; exact hvl ▸ hgEq }

private theorem applyGuardState_curOk {st st' : PatScanState} {off₀ curOff : Nat}
    {fld : String} {op : XedGuardOp} {v : Nat}
    (hcur : scanCurOk st off₀ curOff) (hg : applyGuardState st fld op v = some st') :
    scanCurOk st' off₀ curOff := by
  have hs := applyGuardState_spec hg
  intro hf
  rw [hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1] at hf
  rw [hs.1, hs.2.1]
  exact hcur hf

private theorem ntImmShape?_ne_none {nm : String} {ish : ImmShape}
    (h : ntImmShape? nm = some ish) : ish ≠ .none := by
  by_cases h1 : nm = "ONE";      · subst h1; cases h; decide
  by_cases h2 : nm = "SIMM8";    · subst h2; cases h; decide
  by_cases h3 : nm = "UIMM8";    · subst h3; cases h; decide
  by_cases h4 : nm = "SIMMz";    · subst h4; cases h; decide
  by_cases h5 : nm = "UIMMv";    · subst h5; cases h; decide
  by_cases h6 : nm = "BRDISP8";  · subst h6; cases h; decide
  by_cases h7 : nm = "BRDISP32"; · subst h7; cases h; decide
  dsimp only [ntImmShape?] at h; unfold ntImmShape?.match_1 at h
  simp only [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3, dite_eq_right h4,
    dite_eq_right h5, dite_eq_right h6, dite_eq_right h7] at h
  cases h

private theorem step_bits_srm0_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (bs : List XedBitVal) (rest2 : List XedPatTok) (st stEnd : PatScanState)
    (env : FieldEnv) (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat} {hi : Nat}
    (hcur : scanCurOk st off₀ curOff)
    (henv : envPrefixOk env₁ env
      (.bits bs :: .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hb5 : bits5ToNat? bs = some hi)
    (hnotB : !(st.srmBase?.isSome || st.modIs3?.isSome || st.immShape != .none ||
      st.seenModrmNt) = true)
    (hscan : scanPatToks { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] } rest2 =
      some stEnd)
    (hmat : matchPatToks bytes
      (.bits bs :: .capture "SRM" [.b0, .b0, .b0] :: .guard "SRM" .eq 0 :: rest2)
      env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1,
      scanPatToks st1 rest2 = some stEnd ∧
      matchPatToks bytes rest2 env1 curOff1 [] = some (env₂, off₂) ∧
      envPrefixOk env₁ env1 rest2 ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧ scanCurOk st1 off₀ curOff1 := by
  have hnot : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
      (st.immShape != .none) = false ∧ st.seenModrmNt = false := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
      not_or, Bool.not_eq_true] at hnotB
    exact ⟨hnotB.1.1.1, hnotB.1.1.2, hnotB.1.2, hnotB.2⟩
  have hcurOff : curOff = off₀ + st.opcodes.length := by
    have ho := hcur (by simp [hnot.2.1, hnot.2.2.2, hnot.2.2.1])
    simp [hnot.1] at ho; exact ho
  obtain ⟨hlen5, hhi32, _⟩ := bits5ToNat?_spec hb5
  dsimp only [matchPatToks] at hmat
  rw [hlen5, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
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
        cases hge : evalGuard (env.set "SRM" v3) "SRM" .eq 0 with
        | false => rw [hge] at hmat; cases hmat
        | true =>
          rw [hge, ite_eq_left rfl] at hmat
          have hmod0 : byte.toNat % 8 = 0 := matchBitVals_b0_3_byte byte hm3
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
                have h := hnot.1; rw [hs] at h; cases h
              mod_ok := fun m hm => by
                have h := hnot.2.1; rw [hm] at h; cases h }
          have hcur' : scanCurOk { st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] }
              off₀ (curOff + 1) := fun _ => by
            simp only [List.length_append, List.length_singleton, hnot.1,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
          exact ⟨{ st with opcodes := st.opcodes ++ [UInt8.ofNat (hi * 8)] },
            env.set "SRM" v3, curOff + 1, hscan, hmat, henv', hinv', hcur'⟩

local macro "xed_scan_step!" ih:term "," rest:term "," st:term "," env:term "," off:term ","
    hsafe:term "," henv:term "," hinv:term "," hcur:term "," hscan:term "," hmat:term : tactic =>
  `(tactic| exact $ih _ _ _ $rest $st _ $env $off $hsafe $henv $hinv $hcur $hscan $hmat)

private theorem scanStep_nt_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (nm : String) (rest : List XedPatTok) (st stEnd : PatScanState) (env : FieldEnv)
    (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hsafe : safePrefixToks (.nt nm :: rest))
    (henv : envPrefixOk env₁ env (.nt nm :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hcur : scanCurOk st off₀ curOff)
    (hscan : scanPatToks st (.nt nm :: rest) = some stEnd)
    (hmat : matchPatToks bytes (.nt nm :: rest) env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1,
      scanPatToks st1 rest = some stEnd ∧
      matchPatToks bytes rest env1 curOff1 [] = some (env₂, off₂) ∧
      envPrefixOk env₁ env1 rest ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧
      scanCurOk st1 off₀ curOff1 := by
  dsimp only [matchPatToks, List.isEmpty] at hmat
  rw [ite_eq_right (by decide)] at hmat
  cases hev : evalPatternNt bytes curOff env nm with
  | none => rw [hev] at hmat; cases hmat
  | some r1 =>
    rw [hev] at hmat; dsimp only at hmat
    have henv' : envPrefixOk env₁ r1.1 rest := by
      refine ⟨fun fld hmem => ?_, ?_⟩
      · have henvF := henv.1 fld hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        have hne : fld ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
            "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH", "ELEMENT_SIZE", "NELEM"] := by
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact (evalPatternNt_preserves bytes curOff env nm hne hev).trans henvF
      · cases hres : (nm == "FORCE64" || nm == "IMMUNE66" || nm == "IMMUNE66_LOOP64" ||
            nm == "REFINING66" || nm == "IGNORE66")
        · have hoszEq := evalPatternNt_preserves_osz bytes curOff env nm hres hev
          exact (envPrefixOk_tail henv).2.elim Or.inl (fun ho => Or.inr (hoszEq.trans ho))
        · have hno := hsafe.2
          dsimp only [noOszAfterReset] at hno
          rw [hres] at hno; simp only [↓reduceIte] at hno
          exact Or.inl hno
    change (if nm == "MODRM" then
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
      | none => none) = some stEnd at hscan
    by_cases h1 : (nm == "MODRM") = true
    · rw [ite_eq_left h1] at hscan
      by_cases hnot : (st.modIs3? != some false || st.seenModrmNt || st.immShape != .none) = true
      · rw [ite_eq_left hnot] at hscan; cases hscan
      · rw [ite_eq_right hnot] at hscan
        have hinv' : ScanPrefixInv { st with seenModrmNt := true } env₁ bytes off₀ :=
          { hinv with
            seen_nt_mod := fun _ => by
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hnot
              exact hnot.1.1 }
        have hcur' : scanCurOk { st with seenModrmNt := true } off₀ r1.2 := fun hf => by simp at hf
        exact ⟨_, r1.1, r1.2, hscan, hmat, henv', hinv', hcur'⟩
    · rw [ite_eq_right h1] at hscan
      by_cases hm : (nm == "DF64") = true
      · rw [ite_eq_left hm] at hscan
        have heq : nm = "DF64" := beq_iff_eq.mp hm
        have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
        exact ⟨{ st with hasDf64 := true }, r1.1, r1.2, hscan, hmat, henv', { hinv with },
          fun hf => hr1 ▸ hcur hf⟩
      · rw [ite_eq_right hm] at hscan
        by_cases hf64 : (nm == "FORCE64") = true
        · rw [ite_eq_left hf64] at hscan
          have heq : nm = "FORCE64" := beq_iff_eq.mp hf64
          have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
          exact ⟨{ st with hasForce64 := true }, r1.1, r1.2, hscan, hmat, henv', { hinv with },
            fun hf => hr1 ▸ hcur hf⟩
        · rw [ite_eq_right hf64] at hscan
          by_cases him66 : (nm == "IMMUNE66") = true
          · rw [ite_eq_left him66] at hscan
            have heq : nm = "IMMUNE66" := beq_iff_eq.mp him66
            have hr1 : r1.2 = curOff := by
              rw [heq] at hev; dsimp only [evalPatternNt] at hev
              by_cases hrc : (env.get "REP" != 0 && env.get "OSZ" != 0) = true
              · rw [ite_eq_left hrc] at hev; cases hev
              · rw [ite_eq_right hrc] at hev; cases hev; rfl
            exact ⟨{ st with seenImmune66 := true }, r1.1, r1.2, hscan, hmat, henv',
              { hinv with }, fun hf => hr1 ▸ hcur hf⟩
          · rw [ite_eq_right him66] at hscan
            by_cases href66 : (nm == "REFINING66" || nm == "IGNORE66") = true
            · rw [ite_eq_left href66] at hscan
              have hr1 : r1.2 = curOff := by
                simp only [Bool.or_eq_true, beq_iff_eq] at href66
                rcases href66 with rfl | rfl <;> (cases hev; rfl)
              exact ⟨{ st with seenRefining66 := true }, r1.1, r1.2, hscan, hmat, henv',
                { hinv with }, fun hf => hr1 ▸ hcur hf⟩
            · rw [ite_eq_right href66] at hscan
              by_cases hloop : (nm == "IMMUNE66_LOOP64") = true
              · rw [ite_eq_left hloop] at hscan
                cases hdf : st.hasDf64
                · rw [hdf] at hscan; cases hscan
                · rw [hdf] at hscan
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hscan
                  have heq : nm = "IMMUNE66_LOOP64" := beq_iff_eq.mp hloop
                  have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                  exact ⟨st, r1.1, r1.2, hscan, hmat, henv', hinv, fun hf => hr1 ▸ hcur hf⟩
              · rw [ite_eq_right hloop] at hscan
                by_cases himm :
                    (nm == "BRANCH_HINT" || nm == "CET_NO_TRACK" || nm == "REMOVE_SEGMENT") = true
                · rw [ite_eq_left himm] at hscan
                  have hr1 : r1.2 = curOff := by
                    simp only [Bool.or_eq_true, beq_iff_eq] at himm
                    rcases himm with (rfl | rfl) | rfl <;> (cases hev; rfl)
                  exact ⟨st, r1.1, r1.2, hscan, hmat, henv', hinv, fun hf => hr1 ▸ hcur hf⟩
                · rw [ite_eq_right himm] at hscan
                  by_cases he32 : (nm == "ESIZE_32_BITS") = true
                  · rw [ite_eq_left he32] at hscan
                    have heq : nm = "ESIZE_32_BITS" := beq_iff_eq.mp he32
                    have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                    exact ⟨{ st with seenEvex := true, evexEsize := 32 }, r1.1, r1.2, hscan, hmat,
                      henv', { hinv with }, fun hf => hr1 ▸ hcur hf⟩
                  · rw [ite_eq_right he32] at hscan
                    by_cases he64 : (nm == "ESIZE_64_BITS") = true
                    · rw [ite_eq_left he64] at hscan
                      have heq : nm = "ESIZE_64_BITS" := beq_iff_eq.mp he64
                      have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                      exact ⟨{ st with seenEvex := true, evexEsize := 64 }, r1.1, r1.2, hscan, hmat,
                        henv', { hinv with }, fun hf => hr1 ▸ hcur hf⟩
                    · rw [ite_eq_right he64] at hscan
                      by_cases hnf : (nm == "NELEM_FULL" || nm == "NELEM_FULLMEM") = true
                      · rw [ite_eq_left hnf] at hscan
                        have hr1 : r1.2 = curOff := by
                          simp only [Bool.or_eq_true, beq_iff_eq] at hnf
                          rcases hnf with rfl | rfl <;> (
                            cases hvl : (env.get "VL" == 2) <;>
                              simp [evalPatternNt, hvl] at hev
                            subst hev; rfl)
                        let ne := if st.evexEsize == 64 then 8 else 16
                        exact ⟨{ st with seenEvex := true, evexNelem := ne }, r1.1, r1.2, hscan,
                          hmat, henv', { hinv with }, fun hf => hr1 ▸ hcur hf⟩
                      · rw [ite_eq_right hnf] at hscan
                        by_cases hno : (nm == "NELEM_ONE") = true
                        · rw [ite_eq_left hno] at hscan
                          have heq : nm = "NELEM_ONE" := beq_iff_eq.mp hno
                          have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                          exact ⟨{ st with seenEvex := true, evexNelem := 1 }, r1.1, r1.2, hscan,
                            hmat, henv', { hinv with }, fun hf => hr1 ▸ hcur hf⟩
                        · rw [ite_eq_right hno] at hscan
                          by_cases hnt4 : (nm == "NELEM_TUPLE4") = true
                          · rw [ite_eq_left hnt4] at hscan
                            have heq : nm = "NELEM_TUPLE4" := beq_iff_eq.mp hnt4
                            have hr1 : r1.2 = curOff := by subst heq; cases hev; rfl
                            exact ⟨{ st with seenEvex := true, evexNelem := 4 }, r1.1, r1.2, hscan,
                              hmat, henv', { hinv with }, fun hf => hr1 ▸ hcur hf⟩
                          · rw [ite_eq_right hnt4] at hscan
                            cases hnt : ntImmShape? nm with
                            | none => rw [hnt] at hscan; cases hscan
                            | some ish =>
                              rw [hnt] at hscan; dsimp only at hscan
                              by_cases hisn : (st.immShape != .none) = true
                              · rw [ite_eq_left hisn] at hscan; cases hscan
                              · rw [ite_eq_right hisn] at hscan
                                have hcur' : scanCurOk { st with immShape := ish } off₀ r1.2 :=
                                  fun hf => by
                                    have hne : ish ≠ .none := ntImmShape?_ne_none hnt
                                    simp [hne] at hf
                                exact ⟨{ st with immShape := ish }, r1.1, r1.2, hscan, hmat, henv',
                                  { hinv with }, hcur'⟩

private theorem scanStep_bits_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (bs : List XedBitVal) (rest : List XedPatTok) (st stEnd : PatScanState) (env : FieldEnv)
    (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hsafe : safePrefixToks (.bits bs :: rest))
    (henv : envPrefixOk env₁ env (.bits bs :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hcur : scanCurOk st off₀ curOff)
    (hscan : scanPatToks st (.bits bs :: rest) = some stEnd)
    (hmat : matchPatToks bytes (.bits bs :: rest) env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1 rest',
      rest'.length ≤ rest.length ∧
      safePrefixToks rest' ∧
      envPrefixOk env₁ env1 rest' ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧
      scanCurOk st1 off₀ curOff1 ∧
      scanPatToks st1 rest' = some stEnd ∧
      matchPatToks bytes rest' env1 curOff1 [] = some (env₂, off₂) := by
  rcases scanPatToks_bits_elim hscan with
    ⟨b, hb8, hnotB, hscan'⟩ | ⟨hi, rest2, _, hb5, hrest, hnotB, hscan'⟩ |
      ⟨hi, rest2, _, hb5, hrest, hnotB, hscan'⟩
  · have hnot : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false ∧ st.seenModrmNt = false := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
        not_or, Bool.not_eq_true] at hnotB
      exact ⟨hnotB.1.1.1, hnotB.1.1.2, hnotB.1.2, hnotB.2⟩
    obtain ⟨hlen8, _⟩ := bits8ToByte?_spec hb8
    have hcurOff : curOff = off₀ + st.opcodes.length := by
      have ho := hcur (by simp [hnot.2.1, hnot.2.2.2, hnot.2.2.1])
      simp [hnot.1] at ho; exact ho
    dsimp only [matchPatToks] at hmat
    rw [hlen8, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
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
              have h := hnot.1; rw [hs] at h; cases h
            mod_ok := fun m hm => by
              have h := hnot.2.1; rw [hm] at h; cases h }
        have hcur' : scanCurOk { st with opcodes := st.opcodes ++ [byte] } off₀ (curOff + 1) :=
          fun _ => by
            simp only [List.length_append, List.length_singleton, hnot.1,
              Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            omega
        exact ⟨_, env, curOff + 1, rest, Nat.le_refl _, safePrefixToks_tail hsafe,
          envPrefixOk_tail henv, hinv', hcur', hscan', hmat⟩
  · have hnot : st.srmBase?.isSome = false ∧ st.modIs3?.isSome = false ∧
        (st.immShape != .none) = false := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
        not_or, Bool.not_eq_true] at hnotB
      exact ⟨hnotB.1.1, hnotB.1.2, hnotB.2⟩
    subst hrest
    have hsntF : st.seenModrmNt = false := by
      cases hsn : st.seenModrmNt
      · rfl
      · have hm := hinv.seen_nt_mod hsn; simp [hm] at hnot
    have hcurOff : curOff = off₀ + st.opcodes.length := by
      have ho := hcur (by simp [hnot.2.1, hsntF, hnot.2.2])
      simp [hnot.1] at ho; exact ho
    obtain ⟨hlen5, hhi32, _⟩ := bits5ToNat?_spec hb5
    dsimp only [matchPatToks] at hmat
    rw [hlen5, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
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
        have hdiv : byte.toNat / 8 = hi := by rw [← hv5Eq, hval5, byteBitsMSB_take5_fold]
        have hlen3 : ([XedBitVal.wild, .wild, .wild] : List XedBitVal).length = 3 := rfl
        have hdrop5len : ((byteBitsMSB byte).drop 5).length = 3 := by simp [byteBitsMSB]
        rw [hlen3, takeBits_buf_le bytes (curOff + 1) 3 _ (by omega)] at hmat
        dsimp only at hmat
        cases hm3 : matchBitVals [.wild, .wild, .wild]
            (((byteBitsMSB byte).drop 5).take 3) with
        | none => rw [hm3] at hmat; cases hmat
        | some v3 =>
          rw [hm3] at hmat; dsimp only at hmat
          have hdrop8 : ((byteBitsMSB byte).drop 5).drop 3 = [] := by simp [byteBitsMSB]
          rw [hdrop8] at hmat
          have henv' : envPrefixOk env₁ (env.set "SRM" v3) rest2 :=
            envPrefixOk_set_ne (by decide) (envPrefixOk_tail (envPrefixOk_tail henv))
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
          exact ⟨_, env.set "SRM" v3, curOff + 1, rest2, Nat.le_succ _,
            safePrefixToks_tail (safePrefixToks_tail hsafe), henv', hinv', hcur', hscan', hmat⟩
  · subst hrest
    obtain ⟨st1, env1, curOff1, hscan'', hmat', henv', hinv', hcur'⟩ :=
      step_bits_srm0_prefix bytes env₁ off₀ bs rest2 st stEnd env curOff hcur henv hinv
        hb5 hnotB hscan' hmat
    exact ⟨st1, env1, curOff1, rest2, by dsimp only [List.length]; omega,
      safePrefixToks_tail (safePrefixToks_tail (safePrefixToks_tail hsafe)),
      henv', hinv', hcur', hscan'', hmat'⟩

private theorem scanStep_capture_prefix (bytes : ByteArray) (env₁ : FieldEnv) (off₀ : Nat)
    (fld : String) (modPat : List XedBitVal) (rest : List XedPatTok) (st stEnd : PatScanState)
    (env : FieldEnv) (curOff : Nat) {env₂ : FieldEnv} {off₂ : Nat}
    (hsafe : safePrefixToks (.capture fld modPat :: rest))
    (henv : envPrefixOk env₁ env (.capture fld modPat :: rest))
    (hinv : ScanPrefixInv st env₁ bytes off₀)
    (hcur : scanCurOk st off₀ curOff)
    (hscan : scanPatToks st (.capture fld modPat :: rest) = some stEnd)
    (hmat : matchPatToks bytes (.capture fld modPat :: rest) env curOff [] = some (env₂, off₂)) :
    ∃ st1 env1 curOff1 rest2,
      rest2.length ≤ rest.length ∧
      safePrefixToks rest2 ∧
      envPrefixOk env₁ env1 rest2 ∧
      ScanPrefixInv st1 env₁ bytes off₀ ∧
      scanCurOk st1 off₀ curOff1 ∧
      scanPatToks st1 rest2 = some stEnd ∧
      matchPatToks bytes rest2 env1 curOff1 [] = some (env₂, off₂) := by
  have hcase : ∃ (mid : List XedPatTok) (op : XedGuardOp) (rp : List XedBitVal) (rf : Option Nat)
      (rest2 : List XedPatTok),
      (mid = [] ∨ mid = [.guard "BCRC" .eq 0, .guard "UBIT" .eq 1] ∨ mid = [.guard "UBIT" .eq 1]) ∧
      fld = "MOD" ∧
      ((modPat = [.b1, .b1] ∧ op = .eq) ∨ (modPat = [.wild, .wild] ∧ op = .neq)) ∧
      rest = .guard "MOD" op 3 :: mid ++
        [.capture "REG" rp, .capture "RM" [.wild, .wild, .wild]] ++ rest2 ∧
      (st.modIs3?.isSome || st.srmBase?.isSome || st.immShape != .none) = false ∧
      parseRegPat? rp = some rf ∧
      scanPatToks { st with
        seenEvex := st.seenEvex || !mid.isEmpty
        modIs3? := some (op == .eq), regFixed? := rf } rest2 =
        some stEnd := by
    rcases scanPatToks_capture_elim hscan with
      ⟨mid, rp, rest2, rf, hmid, h1, h2, h3, hnotB, hrp, hs⟩ |
        ⟨mid, rp, rest2, rf, hmid, h1, h2, h3, hnotB, hrp, hs⟩
    · refine ⟨mid, .eq, rp, rf, rest2, ?_, h1, Or.inl ⟨h2, rfl⟩, h3, ?_, hrp, hs⟩
      · rcases hmid with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · simp only [Bool.not_eq_true'] at hnotB; exact hnotB
    · refine ⟨mid, .neq, rp, rf, rest2, ?_, h1, Or.inr ⟨h2, rfl⟩, h3, ?_, hrp, hs⟩
      · rcases hmid with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · simp only [Bool.not_eq_true'] at hnotB; exact hnotB
  rcases hcase with ⟨mid, op, rp, rf, rest2, hmid, hfld, hmodOp, hrest, hnotT, hrp, hmodEq⟩
  subst hfld; subst hrest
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
  dsimp only [matchPatToks] at hmat
  rw [hlenMod, takeBits_empty_pos bytes curOff (by decide) (by decide)] at hmat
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
      rw [List.cons_append, List.cons_append] at hmat
      dsimp only [matchPatToks] at hmat
      cases hevg : evalGuard (env.set "MOD" vMod) "MOD" op 3 with
      | false => rw [hevg] at hmat; cases hmat
      | true =>
        rw [hevg, ite_eq_left rfl] at hmat
        have hge := evalGuard_eq_iff.mp hevg
        rw [FieldEnv.get_set_eq, hvModEq] at hge
        have hm3 : (byte.toNat / 64 == 3) = (op == .eq) := by
          rcases hmodOp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp only at hge; simp [hge]
          · simp only at hge; simp [beq_false_of_ne hge]
        have hmatMid : matchPatToks bytes
            (.capture "REG" rp :: .capture "RM" [.wild, .wild, .wild] :: rest2)
            (env.set "MOD" vMod) (curOff + 1) ((byteBitsMSB byte).drop 2) = some (env₂, off₂) := by
          rcases hmid with rfl | rfl | rfl
          · simpa using hmat
          · simp only [List.cons_append, List.nil_append, matchPatToks] at hmat
            split at hmat
            · split at hmat
              · exact hmat
              · cases hmat
            · cases hmat
          · simp only [List.cons_append, List.nil_append, matchPatToks] at hmat
            split at hmat
            · exact hmat
            · cases hmat
        clear hmat; have hmat := hmatMid; clear hmatMid
        dsimp only [matchPatToks] at hmat
        have hdrop2 : ((byteBitsMSB byte).drop 2).length = 6 := by simp [byteBitsMSB]
        have hrpLen : rp.length = 3 := parseRegPat?_len hrp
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
          have hdrop5 : (((byteBitsMSB byte).drop 2).drop 3).length = 3 := by simp [byteBitsMSB]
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
            have henvRest : envPrefixOk env₁ env rest2 := by
              rcases hmid with rfl | rfl | rfl
              · exact envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail henv)))
              · exact envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail
                  (envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail henv)))))
              · exact envPrefixOk_tail (envPrefixOk_tail (envPrefixOk_tail
                  (envPrefixOk_tail (envPrefixOk_tail henv))))
            have hsafeRest : safePrefixToks rest2 := by
              rcases hmid with rfl | rfl | rfl
              · exact safePrefixToks_tail (safePrefixToks_tail
                  (safePrefixToks_tail (safePrefixToks_tail hsafe)))
              · exact safePrefixToks_tail (safePrefixToks_tail (safePrefixToks_tail
                  (safePrefixToks_tail (safePrefixToks_tail (safePrefixToks_tail hsafe)))))
              · exact safePrefixToks_tail (safePrefixToks_tail (safePrefixToks_tail
                  (safePrefixToks_tail (safePrefixToks_tail hsafe))))
            have henv' : envPrefixOk env₁
                (((env.set "MOD" vMod).set "REG" vReg).set "RM" vRm) rest2 :=
              envPrefixOk_set_ne (by decide) (envPrefixOk_set_ne (by decide)
                (envPrefixOk_set_ne (by decide) henvRest))
            have hinv' : ScanPrefixInv
                { st with
                  seenEvex := st.seenEvex || !mid.isEmpty
                  modIs3? := some (op == .eq), regFixed? := rf }
                env₁ bytes off₀ :=
              { hinv with
                seen_nt_mod := fun h => absurd h (by simp [hsntF])
                mod_none_reg := fun h => by simp at h
                mod_ok := fun m hm => by
                  cases hm
                  exact ⟨byte, hcurOff ▸ hrb, hm3, hregAll⟩ }
            have hcur' : scanCurOk
                { st with
                  seenEvex := st.seenEvex || !mid.isEmpty
                  modIs3? := some (op == .eq), regFixed? := rf }
                off₀ (curOff + 1) := fun hf => by simp at hf
            exact ⟨_, (((env.set "MOD" vMod).set "REG" vReg).set "RM" vRm), curOff + 1, rest2,
              by simp; omega, hsafeRest, henv', hinv', hcur', hmodEq, hmat⟩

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
    change some st = some stEnd at hscan; injection hscan with hscan
    subst hscan; exact hinv
  | .guard fld op v :: rest, st, stEnd, env, curOff, env₂, off₂,
      hsafe, henv, hinv, hcur, hscan, hmat => by
    change ((applyGuardState st fld op v).bind fun st' => scanPatToks st' rest) =
      some stEnd at hscan
    cases hg : applyGuardState st fld op v with
    | none => rw [hg] at hscan; cases hscan
    | some st' =>
      rw [hg] at hscan; dsimp only [Option.bind] at hscan
      dsimp only [matchPatToks] at hmat
      cases heval : evalGuard env fld op v with
      | false => rw [heval] at hmat; cases hmat
      | true =>
        rw [heval, ite_eq_left rfl] at hmat
        xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st', env, curOff,
          (safePrefixToks_tail hsafe), (envPrefixOk_tail henv),
          (applyGuardState_inv henv hinv heval hg), (applyGuardState_curOk hcur hg), hscan, hmat
  | .nt nm :: rest, st, stEnd, env, curOff, env₂, off₂, hsafe, henv, hinv, hcur, hscan, hmat => by
    obtain ⟨st1, env1, curOff1, hscan', hmat', henv', hinv', hcur'⟩ :=
      scanStep_nt_prefix bytes env₁ off₀ nm rest st stEnd env curOff
        hsafe henv hinv hcur hscan hmat
    xed_scan_step! matchPatToks_scanPatToks_prefix, rest, st1, env1, curOff1,
      (safePrefixToks_tail hsafe), henv', hinv', hcur', hscan', hmat'
  | .bits bs :: rest, st, stEnd, env, curOff, env₂, off₂, hsafe, henv, hinv, hcur, hscan, hmat => by
    obtain ⟨st1, env1, curOff1, rest', hlen, hsafe', henv', hinv', hcur', hscan', hmat'⟩ :=
      scanStep_bits_prefix bytes env₁ off₀ bs rest st stEnd env curOff
        hsafe henv hinv hcur hscan hmat
    have _ : rest'.length < (XedPatTok.bits bs :: rest).length := Nat.lt_succ_of_le hlen
    xed_scan_step! matchPatToks_scanPatToks_prefix, rest', st1, env1, curOff1,
      hsafe', henv', hinv', hcur', hscan', hmat'
  | .capture fld modPat :: rest, st, stEnd, env, curOff, env₂, off₂,
      hsafe, henv, hinv, hcur, hscan, hmat => by
    obtain ⟨st1, env1, curOff1, rest', hlen, hsafe', henv', hinv', hcur', hscan', hmat'⟩ :=
      scanStep_capture_prefix bytes env₁ off₀ fld modPat rest st stEnd env curOff
        hsafe henv hinv hcur hscan hmat
    have _ : rest'.length < (XedPatTok.capture fld modPat :: rest).length :=
      Nat.lt_succ_of_le hlen
    xed_scan_step! matchPatToks_scanPatToks_prefix, rest', st1, env1, curOff1,
      hsafe', henv', hinv', hcur', hscan', hmat'
termination_by toks => toks.length

end LeanQbe.T.Amd64.Native
