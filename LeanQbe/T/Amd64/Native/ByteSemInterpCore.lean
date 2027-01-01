module

public import LeanQbe.T.Amd64.Native.ByteSemInterpVec

/-!
# x86-64 Decode Completeness, Determinism & Core Kraken Translator
(`LeanQbe.T.Amd64.Native.ByteSemInterpCore`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`):
1. `decodeXed?_complete` and `xedDecodes_deterministic`: completeness of `decodeXed?` over all
   `292` verbatim Intel XED blocks (`XedDecodes`) and variable-length (`1..15`B) uniqueness.
2. `decodeToKrakenCore`, `decodeToKrakenBody`, `decodeToKraken`, and `xedDecodes_opsClean`:
   constructive Kraken translator definitions and operand-cleanliness invariant re-exported by
   `LeanQbe.T.Amd64.Native.ByteSemInterp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2 Kraken.X64

/-! ## 1. `decodeXed?_complete` & `xedDecodes_deterministic` -/

private theorem ite_none_eq_some {α : Type} {c : Bool} {rest : Option α} {v : α}
    (h : (if c then none else rest) = some v) : c = false ∧ rest = some v := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem matchPatToks_hasGuard (bytes : ByteArray) {fld : String} {v : Nat}
    (hfld : fld ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH", "ELEMENT_SIZE", "NELEM"]) :
    ∀ (toks : List XedPatTok) (env : FieldEnv) (off : Nat) (buf : List Bool)
      {env' : FieldEnv} {off' : Nat},
      (∀ t ∈ toks, match t with | .capture f _ => f ≠ fld | _ => true) →
      XedPatTok.guard fld .eq v ∈ toks →
      matchPatToks bytes toks env off buf = some (env', off') → env.get fld = v
  | [], _, _, _, _, _, _, hmem, _ => by cases hmem
  | tok :: rest, env, off, buf, env', off', hsafe, hmem, hmat => by
    have hsafeR : ∀ t ∈ rest, match t with | .capture f _ => f ≠ fld | _ => true :=
      fun t hm => hsafe t (List.mem_cons_of_mem _ hm)
    have hrest := fun (hne : tok ≠ .guard fld .eq v) =>
      match List.mem_cons.mp hmem with | Or.inl h => absurd h.symm hne | Or.inr h => h
    cases tok with
    | bits bs =>
      change (match takeBits bytes off buf bs.length with
        | none => none
        | some (bits, off1, buf1) =>
          match matchBitVals bs bits with
          | some _ => matchPatToks bytes rest env off1 buf1
          | none => none) = some (env', off') at hmat
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at hmat; cases hmat
      | some r1 =>
        rcases r1 with ⟨bits, off1, buf1⟩
        rw [htk] at hmat
        change (match matchBitVals bs bits with
          | some _ => matchPatToks bytes rest env off1 buf1
          | none => none) = some (env', off') at hmat
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at hmat; cases hmat
        | some _ =>
          rw [hm] at hmat
          exact matchPatToks_hasGuard bytes hfld rest env off1 buf1 hsafeR
            (hrest nofun) hmat
    | capture f bs =>
      have hfne : f ≠ fld := hsafe (.capture f bs) List.mem_cons_self
      change (match takeBits bytes off buf bs.length with
        | none => none
        | some (bits, off1, buf1) =>
          match matchBitVals bs bits with
          | none => none
          | some v1 => matchPatToks bytes rest (env.set f v1) off1 buf1) =
        some (env', off') at hmat
      cases htk : takeBits bytes off buf bs.length with
      | none => rw [htk] at hmat; cases hmat
      | some r1 =>
        rcases r1 with ⟨bits, off1, buf1⟩
        rw [htk] at hmat
        change (match matchBitVals bs bits with
          | none => none
          | some v1 => matchPatToks bytes rest (env.set f v1) off1 buf1) =
          some (env', off') at hmat
        cases hm : matchBitVals bs bits with
        | none => rw [hm] at hmat; cases hmat
        | some v1 =>
          rw [hm] at hmat
          have ih := matchPatToks_hasGuard bytes hfld rest (env.set f v1) off1 buf1
            hsafeR (hrest nofun) hmat
          rwa [FieldEnv.get_set_ne env hfne.symm v1] at ih
    | guard f op v0 =>
      change (if evalGuard env f op v0 then matchPatToks bytes rest env off buf
        else none) = some (env', off') at hmat
      cases hev : evalGuard env f op v0 with
      | false => rw [hev] at hmat; cases hmat
      | true =>
        rw [hev, ite_eq_left rfl] at hmat
        rcases List.mem_cons.mp hmem with h | h
        · cases h; exact evalGuard_eq_iff.mp hev
        · exact matchPatToks_hasGuard bytes hfld rest env off buf hsafeR h hmat
    | nt nm =>
      change (if !buf.isEmpty then none
        else match evalPatternNt bytes off env nm with
          | none => none
          | some (env1, off1) => matchPatToks bytes rest env1 off1 []) =
        some (env', off') at hmat
      cases hb : buf.isEmpty with
      | false => rw [hb] at hmat; cases hmat
      | true =>
        rw [hb] at hmat
        change (match evalPatternNt bytes off env nm with
          | none => none
          | some (env1, off1) => matchPatToks bytes rest env1 off1 []) =
          some (env', off') at hmat
        cases he : evalPatternNt bytes off env nm with
        | none => rw [he] at hmat; cases hmat
        | some r1 =>
          rcases r1 with ⟨env1, off1⟩
          rw [he] at hmat
          exact (evalPatternNt_preserves bytes off env nm hfld he).symm.trans
            (matchPatToks_hasGuard bytes hfld rest env1 off1 [] hsafeR (hrest nofun) hmat)

private theorem xedDecodes_formCovered {bytes : ByteArray} {x : XedDecodedInst}
    (hx : XedDecodes bytes x) :
    ∃ (blkIdx ci bi fi : Nat) (hlt : blkIdx < xedSubsetBlocks.size)
      (hci : ci < xedSubsetRawChunks.length) (_hbi : bi < (xedSubsetRawChunks[ci]'hci).length)
      (forms : List XedForm) (form : XedForm) (hfiLt : fi < forms.length) (sp : XedSpace)
      (mp off₀ len : Nat) (env₁ env₂ : FieldEnv) (a : String) (rest : List String)
      (d : XedFormDesc),
      blkIdx = chunkPrefixSum xedSubsetRawChunks ci + bi ∧
      (xedSubsetBlocks[blkIdx]'hlt).2 = xedJoinLines (a :: rest) ∧
      parseXedBlock (xedJoinLines (a :: rest)) = .ok forms ∧ forms[fi]'hfiLt = form ∧
      evalSpinePrefix bytes = some (sp, mp, env₁, off₀) ∧ form.space = sp ∧ form.mapNo = mp ∧
      matchPatToks bytes form.pattern env₁ off₀ [] = some (env₂, len) ∧
      1 ≤ len ∧ len ≤ 15 ∧ len ≤ bytes.size ∧
      x = { len := len, iclass := form.iclass, iform := form.iform,
            env := env₂, ops := evalFormOperands form env₂ } ∧
      formPrefixSafe form = true ∧ extractFormDesc form = some d ∧
      ((if d.key.isVex || rolesUseZmm d.roles then match scanPatToks {} form.pattern with
          | some st => st.seenVexPp | none => false else true) &&
       (if iclassRequiresRep0 d.key.iclass then match scanPatToks {} form.pattern with
          | some st => st.seenRep0 | none => false else true) &&
       (if d.reqNovsr then (form.pattern.any fun | .guard "VEXDEST3" .eq 1 => true | _ => false) &&
          (form.pattern.any fun | .guard "VEXDEST210" .eq 7 => true | _ => false) else true) &&
       (rulesForChunk ci).any fun e => e.chunkIdx == ci && e.blkInChunk == bi &&
         e.formIdx == fi && eqFormDesc e.desc d) = true := by
  rcases hx with @⟨blkIdx, hlt, forms, form, sp, mp, off₀, len, env₁, env₂,
      hparse, hmem, hsp, hmatch, hlen1, hlen15, hlenB⟩
  obtain ⟨ci, bi, hci, hbi, hidxEq, hget⟩ := exists_chunk_of_flat xedSubsetRawChunks blkIdx hlt
  have hblk2 : (xedSubsetBlocks[blkIdx]'hlt).2 =
      xedJoinLines ((xedSubsetRawChunks[ci]'hci)[bi]'hbi).2 := congrArg Prod.snd hget
  obtain ⟨fi, hfiLt, hfiEq⟩ := List.getElem_of_mem hmem
  obtain ⟨a, rest, formsCov, hlines, hraw, hparseCov, hfiCovFn⟩ :=
    checkChunkCovered_getElem hbi (chunkCovAll ci hci)
  rw [hlines] at hblk2
  have hjn := parseXedBlock_xedJoinLines a rest hraw
  rw [hblk2, hjn] at hparse
  rw [hparse] at hparseCov
  cases hparseCov
  have hfiCov := hfiCovFn fi hfiLt
  rw [hfiEq] at hfiCov
  obtain ⟨hsafe, hnonOr⟩ := Bool.and_eq_true _ _ |>.mp hfiCov
  have hsafeM : ∀ t ∈ form.pattern, match t with
      | .capture fld _ => fld ≠ "MODE" ∧ fld ≠ "REX2" | _ => true := fun t ht => by
    cases t with
    | capture fld bs =>
      exact ⟨formPrefixSafe_no_cap form hsafe (k := "MODE") (by decide) (.capture fld bs) ht,
             formPrefixSafe_no_cap form hsafe (k := "REX2") (by decide) (.capture fld bs) ht⟩
    | bits _ | guard _ _ _ | nt _ => rfl
  have hmr := evalSpinePrefix_mode_rex2 hsp
  delta matchFormAt at hmatch
  obtain ⟨hspNe, hmatch⟩ := ite_none_eq_some hmatch
  rcases Bool.or_eq_false_iff.mp hspNe with ⟨hspB, hmpB⟩
  have hspEq : form.space = sp := by
    cases hc : form.space == sp with
    | true => exact beq_iff_eq.mp hc
    | false => rw [bne, hc] at hspB; cases hspB
  have hmpEq : form.mapNo = mp := by
    cases hc : form.mapNo == mp with
    | true => exact beq_iff_eq.mp hc
    | false => rw [bne, hc] at hmpB; cases hmpB
  cases hmPat : matchPatToks bytes form.pattern env₁ off₀ [] with
  | none => rw [hmPat] at hmatch; cases hmatch
  | some res =>
    rcases res with ⟨env₂', len'⟩
    rw [hmPat] at hmatch
    change (if (1 ≤ len' && len' ≤ 15 && len' ≤ bytes.size) = true then
        some (env₂', len') else none) = some (env₂, len) at hmatch
    cases hok : (1 ≤ len' && len' ≤ 15 && len' ≤ bytes.size) with
    | false => rw [hok] at hmatch; cases hmatch
    | true =>
      rw [hok, ite_eq_left rfl] at hmatch
      obtain ⟨hEq1, hEq2⟩ := Prod.mk.inj (Option.some.inj hmatch)
      subst hEq1 hEq2
      rcases Bool.or_eq_true _ _ |>.mp hnonOr with hnon64 | hdescB
      · have hnone := matchPatToks_non64_false bytes form.pattern env₁ off₀ []
          hsafeM hmr.1 hmr.2 hnon64
        rw [hmPat] at hnone; cases hnone
      · cases hd : extractFormDesc form with
        | none => rw [hd] at hdescB; cases hdescB
        | some d =>
          rw [hd] at hdescB
          exact ⟨blkIdx, ci, bi, fi, hlt, hci, hbi, forms, form, hfiLt, sp, mp, off₀,
            len', env₁, env₂', a, rest, d, hidxEq, hblk2, hjn.trans hparse, hfiEq, hsp,
            hspEq, hmpEq, hmPat, hlen1, hlen15, hlenB, rfl, hsafe, hd, hdescB⟩

private theorem novsr_env_of_form {bytes : ByteArray} {form : XedForm} {env₁ env₂ : FieldEnv}
    {off₀ len : Nat} (hsafe : formPrefixSafe form = true)
    (hmPat : matchPatToks bytes form.pattern env₁ off₀ [] = some (env₂, len))
    {req : Bool}
    (hdescNovsr : (if req then
        (form.pattern.any fun | .guard "VEXDEST3" .eq 1 => true | _ => false) &&
        (form.pattern.any fun | .guard "VEXDEST210" .eq 7 => true | _ => false) else true) = true) :
    (if req then (env₁.get "VEXDEST3" == 1) && (env₁.get "VEXDEST210" == 7) else true) = true := by
  cases req with
  | false => rfl
  | true =>
    rcases Bool.and_eq_true _ _ |>.mp hdescNovsr with ⟨hg1, hg2⟩
    obtain ⟨g3, hm3, hp3⟩ := List.any_eq_true.mp hg1
    obtain ⟨g2, hm2, hp2⟩ := List.any_eq_true.mp hg2
    have hg3 : g3 = .guard "VEXDEST3" .eq 1 := by
      split at hp3 <;> first | rfl | cases hp3
    have hg2 : g2 = .guard "VEXDEST210" .eq 7 := by
      split at hp2 <;> first | rfl | cases hp2
    rw [hg3] at hm3; rw [hg2] at hm2
    have hv3 := matchPatToks_hasGuard bytes (by decide) form.pattern env₁ off₀ []
      (fun t hm => formPrefixSafe_no_cap form hsafe (k := "VEXDEST3") (by decide) t hm)
      hm3 hmPat
    have hv2 := matchPatToks_hasGuard bytes (by decide) form.pattern env₁ off₀ []
      (fun t hm => formPrefixSafe_no_cap form hsafe (k := "VEXDEST210") (by decide) t hm)
      hm2 hmPat
    rw [hv3, hv2]; rfl

/-- Completeness of `decodeXed?` against `XedDecodes` (`<= std3`). -/
public theorem decodeXed?_complete {bytes : ByteArray} {x : XedDecodedInst}
    (hx : XedDecodes bytes x) : decodeXed? bytes = some x := by
  obtain ⟨blkIdx, ci, bi, fi, hlt, hci, hbi, forms, form, hfiLt, sp, mp, off₀, len, env₁, env₂,
    a, rest, d, hidxEq, hblk2, hparse, hfiEq, hsp, hspEq1, hmpEq1, hmPat, hlen1, hlen15,
    hlenB, hxEq, hsafe, hd, hdescB⟩ := xedDecodes_formCovered hx
  subst hxEq
  obtain ⟨hdesc123, hdescRule⟩ := Bool.and_eq_true _ _ |>.mp hdescB
  obtain ⟨hdesc12, hdescNovsr⟩ := Bool.and_eq_true _ _ |>.mp hdesc123
  obtain ⟨hdescVpp, hdescRep0⟩ := Bool.and_eq_true _ _ |>.mp hdesc12
  obtain ⟨e, heChunk, heCond⟩ := List.any_eq_true.mp hdescRule
  obtain ⟨he123, heEqD⟩ := Bool.and_eq_true _ _ |>.mp heCond
  obtain ⟨he12, heFi⟩ := Bool.and_eq_true _ _ |>.mp he123
  obtain ⟨heCi, heBi⟩ := Bool.and_eq_true _ _ |>.mp he12
  have heDesc : e.desc = d := (eqFormDesc_eq_true_iff e.desc d).mp heEqD
  have heAll : e ∈ allRuleEntries := mem_allRuleEntries_of_mem_rulesForChunk hci heChunk
  have hinv0 : ScanPrefixInv {} env₁ bytes off₀ :=
    { seen_nt_mod := nofun, mod_none_reg := fun _ => rfl, opcodes_ok := rfl,
      srm_ok := fun _ => nofun, mod_ok := fun _ => nofun, osz_ok := fun _ => nofun,
      rep_f3 := nofun, rep_0 := nofun, rexw_ok := fun _ => nofun, vexpp_ok := nofun,
      vexvl_ok := nofun }
  have hsafeAll : safePrefixToks form.pattern :=
    ⟨fun t hm => by
      cases t with
      | capture fld bs =>
        exact fun hm' => (formPrefixSafe_no_cap form hsafe hm' (.capture fld bs) hm) rfl
      | bits _ | guard _ _ _ | nt _ => rfl,
     formPrefixSafe_noOszAfterReset form hsafe⟩
  delta extractFormDesc at hd
  obtain ⟨stEnd, hscan, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨roles, hcol, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨hbad, hd⟩ := ite_none_eq_some hd
  obtain ⟨_, hd⟩ := ite_none_eq_some hd
  obtain ⟨_, hd⟩ := ite_none_eq_some hd
  obtain ⟨_, hd⟩ := ite_none_eq_some hd
  obtain ⟨_, hd⟩ := ite_none_eq_some hd
  obtain ⟨_, hd⟩ := ite_none_eq_some hd
  have hdEq : d = {
      key := { iclass := form.iclass, isVex := stEnd.seenVex, opcodes := stEnd.opcodes,
               srmBase? := stEnd.srmBase?, modIs3? := stEnd.modIs3?, regFixed? := stEnd.regFixed?,
               req66? := stEnd.req66?, reqF3 := stEnd.reqF3, reqRexW? := stEnd.reqRexW?,
               vexPp := stEnd.vexPp, immShape := stEnd.immShape },
      mapNo := form.mapNo, hasDf64 := stEnd.hasDf64, hasForce64 := stEnd.hasForce64,
      reqNovsr := stEnd.reqNovsr, roles := roles } := (Option.some.inj hd).symm
  rw [hdEq] at heDesc hdescVpp hdescRep0 hdescNovsr
  rcases Bool.or_eq_false_iff.mp hbad with ⟨hbad1234, _⟩
  rcases Bool.or_eq_false_iff.mp hbad1234 with ⟨hbad123, hbadVl⟩
  rcases Bool.or_eq_false_iff.mp hbad123 with ⟨hbad12, _⟩
  rcases Bool.or_eq_false_iff.mp hbad12 with ⟨_, hbadSp⟩
  have hinvEnd := matchPatToks_scanPatToks_prefix bytes env₁ off₀ form.pattern
    {} stEnd env₁ off₀ hsafeAll ⟨fun _ _ => rfl, Or.inr rfl⟩
    hinv0 (fun _ => rfl) hscan hmPat
  have hmatchE : descMatchesPrefix e.desc sp mp env₁ bytes off₀ = true := by
    rw [heDesc]; delta descMatchesPrefix
    have hspAll :
        (form.space == (if stEnd.seenEvex then XedSpace.evex
            else if stEnd.seenVex then .vex else .legacy) &&
          (stEnd.seenEvex == rolesUseZmm roles) && !(stEnd.seenEvex && stEnd.seenVex)) = true := by
      simpa only [Bool.not_eq_false'] using hbadSp
    simp only [Bool.and_eq_true, beq_iff_eq] at hspAll
    have hspEq : descSpace {
        key := { iclass := form.iclass, isVex := stEnd.seenVex, opcodes := stEnd.opcodes,
                 srmBase? := stEnd.srmBase?, modIs3? := stEnd.modIs3?, regFixed? := stEnd.regFixed?,
                 req66? := stEnd.req66?, reqF3 := stEnd.reqF3, reqRexW? := stEnd.reqRexW?,
                 vexPp := stEnd.vexPp, immShape := stEnd.immShape },
        mapNo := form.mapNo, hasDf64 := stEnd.hasDf64, hasForce64 := stEnd.hasForce64,
        reqNovsr := stEnd.reqNovsr, roles := roles } = sp := by
      dsimp only [descSpace]
      rw [← hspAll.1.2, ← hspAll.1.1, hspEq1]
    have h66 : stEnd.req66?.all (· == (env₁.get "OSZ" == 1)) = true := by
      cases hq : stEnd.req66? with
      | none => rfl
      | some b => exact beq_iff_eq.mpr (hinvEnd.osz_ok b hq).symm
    have hf3 : (!stEnd.reqF3 || (env₁.get "REP" == 3)) = true := by
      cases hf : stEnd.reqF3 with
      | false => rfl
      | true => exact beq_iff_eq.mpr (hinvEnd.rep_f3 hf)
    have hrep0 :
        (if iclassRequiresRep0 form.iclass then env₁.get "REP" == 0 else true) = true := by
      cases hic : iclassRequiresRep0 form.iclass with
      | false => rfl
      | true =>
        rw [hic, hscan] at hdescRep0
        exact beq_iff_eq.mpr (hinvEnd.rep_0 hdescRep0)
    have hrw : stEnd.reqRexW?.all (· == (env₁.get "REXW" == 1)) = true := by
      cases hq : stEnd.reqRexW? with
      | none => rfl
      | some b => exact beq_iff_eq.mpr (hinvEnd.rexw_ok b hq).symm
    have hvpp : (if stEnd.seenVex || rolesUseZmm roles then
        stEnd.vexPp == env₁.get "VEX_PREFIX" else true) = true := by
      cases hv : (stEnd.seenVex || rolesUseZmm roles) with
      | false => rfl
      | true =>
        rw [hv, hscan] at hdescVpp
        exact beq_iff_eq.mpr (hinvEnd.vexpp_ok hdescVpp).symm
    have hvl : (if rolesUseZmm roles then env₁.get "VL" == 2
        else if stEnd.seenVex && !isVexLigIclass form.iclass then
          env₁.get "VL" == (if rolesUseYmm roles then 1 else 0) else true) = true := by
      cases hz : rolesUseZmm roles with
      | true =>
        have hev : stEnd.seenEvex = true := hspAll.1.2.trans hz
        rw [hev] at hbadVl
        have hvlT : (stEnd.seenVexVl && (stEnd.vexVl == 2)) = true := by
          simpa only [Bool.not_eq_false', ↓reduceIte] using hbadVl
        rcases Bool.and_eq_true _ _ |>.mp hvlT with ⟨hseenVl, hvexVl⟩
        rw [hinvEnd.vexvl_ok hseenVl]; exact hvexVl
      | false =>
        have hev : stEnd.seenEvex = false := hspAll.1.2.trans hz
        cases hv : stEnd.seenVex with
        | false => rfl
        | true =>
          cases hlig : isVexLigIclass form.iclass with
          | true => rfl
          | false =>
            have hvlT : (stEnd.seenVexVl &&
                (stEnd.vexVl == if rolesUseYmm roles then 1 else 0)) = true := by
              rw [hev, hv, hlig] at hbadVl
              simpa only [Bool.not_eq_false', Bool.false_eq_true, ↓reduceIte] using hbadVl
            rcases Bool.and_eq_true _ _ |>.mp hvlT with ⟨hseenVl, hvexVl⟩
            rw [hinvEnd.vexvl_ok hseenVl]
            exact hvexVl
    have hnovsr := novsr_env_of_form hsafe hmPat hdescNovsr
    have hsrm : (match stEnd.srmBase? with
        | none => true
        | some base => match readByteAt? bytes (off₀ + stEnd.opcodes.length) with
          | some b => decide (base.toNat ≤ b.toNat ∧ b.toNat < base.toNat + 8)
          | none => false) = true := by
      cases hs : stEnd.srmBase? with
      | none => rfl
      | some base =>
        obtain ⟨b, hrb, hlo, hhi⟩ := hinvEnd.srm_ok base hs
        rw [hrb]; exact decide_eq_true ⟨hlo, hhi⟩
    have hmod : (match stEnd.modIs3?, stEnd.regFixed? with
        | none, none => true
        | m?, r? => match readByteAt? bytes (off₀ + stEnd.opcodes.length) with
          | some b => m?.all (· == (b.toNat / 64 == 3)) && r?.all (· == ((b.toNat / 8) % 8))
          | none => false) = true := by
      cases hm : stEnd.modIs3? with
      | none => rw [hinvEnd.mod_none_reg hm]
      | some m =>
        obtain ⟨b, hrb, hmEq, hregEq⟩ := hinvEnd.mod_ok m hm
        cases hr : stEnd.regFixed? with
        | none =>
          change (match readByteAt? bytes (off₀ + stEnd.opcodes.length) with
            | some b => (m == (b.toNat / 64 == 3)) && true | none => false) = true
          rw [hrb]; change ((m == (b.toNat / 64 == 3)) && true) = true
          rw [beq_iff_eq.mpr hmEq.symm]; rfl
        | some r =>
          change (match readByteAt? bytes (off₀ + stEnd.opcodes.length) with
            | some b => (m == (b.toNat / 64 == 3)) && (r == (b.toNat / 8) % 8)
            | none => false) = true
          rw [hrb]; rw [hr] at hregEq
          change ((m == (b.toNat / 64 == 3)) && (r == (b.toNat / 8) % 8)) = true
          rw [beq_iff_eq.mpr hmEq.symm]; exact hregEq
    refine Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨?_, hsrm⟩, hmod⟩
    change ((descSpace _ == sp) && (form.mapNo == mp) &&
      stEnd.req66?.all (· == (env₁.get "OSZ" == 1)) &&
      (!stEnd.reqF3 || env₁.get "REP" == 3) &&
      (if iclassRequiresRep0 form.iclass then env₁.get "REP" == 0 else true) &&
      stEnd.reqRexW?.all (· == (env₁.get "REXW" == 1)) &&
      (if stEnd.seenVex || rolesUseZmm roles then stEnd.vexPp == env₁.get "VEX_PREFIX" else true) &&
      (if rolesUseZmm roles then env₁.get "VL" == 2
       else if stEnd.seenVex && !isVexLigIclass form.iclass then
         env₁.get "VL" == (if rolesUseYmm roles then 1 else 0) else true) &&
      (if stEnd.reqNovsr then
        env₁.get "VEXDEST3" == 1 && env₁.get "VEXDEST210" == 7 else true) &&
      bytesMatchOpcodes bytes off₀ stEnd.opcodes) = true
    rw [beq_iff_eq.mpr hspEq, beq_iff_eq.mpr hmpEq1, h66, hf3, hrep0, hrw, hvpp, hvl, hnovsr,
      hinvEnd.opcodes_ok]
    rfl
  delta decodeXed?; rw [hsp]
  change (match allRuleEntries.find? (fun e' =>
      descMatchesPrefix e'.desc sp mp env₁ bytes off₀) with
    | none => none | some e => decodeWithForm (entryBlkIdx e) e.formIdx bytes) = _
  cases hfind : allRuleEntries.find? (fun e' =>
      descMatchesPrefix e'.desc sp mp env₁ bytes off₀) with
  | none =>
    have hf := List.find?_eq_none.mp hfind e heAll
    rw [hmatchE] at hf; exact False.elim (hf rfl)
  | some e' =>
    have hid : entryIdEq e e' = true := by
      rcases chunkDisjAll e e' heAll (List.mem_of_find?_eq_some hfind) with heq | hne
      · exact heq
      · have he' := (List.find?_eq_some_iff_append.mp hfind).1
        have hcomp := descsCompat_of_matches hmatchE he'
        rw [hne] at hcomp; cases hcomp
    obtain ⟨hid12, hidFi⟩ := Bool.and_eq_true _ _ |>.mp hid
    obtain ⟨hidCi, hidBi⟩ := Bool.and_eq_true _ _ |>.mp hid12
    have hblkIdx : entryBlkIdx e' = blkIdx := by
      delta entryBlkIdx
      rw [← beq_iff_eq.mp hidCi, ← beq_iff_eq.mp hidBi,
        beq_iff_eq.mp heCi, beq_iff_eq.mp heBi, hidxEq]
    change decodeWithForm (entryBlkIdx e') e'.formIdx bytes = _
    delta decodeWithForm
    rw [hblkIdx, (beq_iff_eq.mp hidFi).symm.trans (beq_iff_eq.mp heFi), dite_eq_left hlt]
    rw [hblk2, hparse]
    dsimp only
    rw [List.getElem?_eq_getElem hfiLt, hfiEq, hsp]
    dsimp only
    have hok : (1 ≤ len && len ≤ 15 && len ≤ bytes.size) = true := by
      rw [decide_eq_true hlen1, decide_eq_true hlen15, decide_eq_true hlenB]; rfl
    have hmf : matchFormAt form sp mp env₁ bytes off₀ = some (env₂, len) := by
      have hspNe : (form.space != sp || form.mapNo != mp) = false := by
        rw [hspEq1, hmpEq1, bne_self_eq_false, bne_self_eq_false]; rfl
      delta matchFormAt; rw [hspNe, hmPat]
      dsimp only; rw [hok]; rfl
    rw [hmf]; dsimp only; rw [hok]; rfl

/-- Determinism of `XedDecodes` over all `292` Intel XED blocks (`<= std3`). -/
public theorem xedDecodes_deterministic {bytes : ByteArray} {x₁ x₂ : XedDecodedInst}
    (h₁ : XedDecodes bytes x₁) (h₂ : XedDecodes bytes x₂) : x₁ = x₂ := by
  have hd₁ := decodeXed?_complete h₁; rw [decodeXed?_complete h₂] at hd₁
  exact (Option.some.inj hd₁).symm

/-! ## 2. Constructive Kraken Decoder (`decodeToKrakenBody` & `decodeToKraken`) -/

/-- Decode a pure memory operand `op` into a Kraken `AddrExpr` (`op.mem? >>= decodeAddr?`). -/
@[expose] public def decodeMem? (op : XedDecOp) : Option AddrExpr :=
  op.mem?.bind decodeAddr?

/-- Internal iclass/operand-parameterized dispatch for `decodeToKrakenBody` so proofs rewrite
`iclass`/`ops`/`osz`/`p66`/`eosz` before unfolding the match table. -/
@[expose] public def decodeToKrakenCore (ic : String) (x : XedDecodedInst) (ops : List XedDecOp)
    (dw osz p66 eosz : Nat) : Option DecodedX64Step :=
  let wrap {w : Width} (op : Operation w) : DecodedX64Step :=
    { len := x.len, instr := .regular .W64 w op }
  let binOp (mk : {w : Width} → Dst w → Operand w → Operation w) : Option DecodedX64Step :=
    match ops with
    | [o0, o1] => do
      let ⟨w, d⟩ ← decodeRmAny? o0 x.env; let s ← decodeOpdW? w o1 x.env; some (wrap (mk d s))
    | _ => none
  let unOp (mk : {w : Width} → Dst w → Operation w) : Option DecodedX64Step :=
    match ops with
    | [o0] => do let ⟨_, d⟩ ← decodeRmAny? o0 x.env; some (wrap (mk d))
    | _ => none
  let shOp (mk : {w : Width} → Dst w → ShiftCountExpr → Operation w) : Option DecodedX64Step :=
    match ops with
    | [o0, o1] => do
      let ⟨_, d⟩ ← decodeRmAny? o0 x.env; let cnt ← decodeShift? o1; some (wrap (mk d cnt))
    | _ => none
  let shdOp (mk : {w : Width} → Dst w → Reg w → ShiftCountExpr → Operation w) :
      Option DecodedX64Step :=
    match ops with
    | [o0, o1, o2] => do
      let ⟨w, d⟩ ← decodeRmAny? o0 x.env; let nm1 ← o1.reg?
      let s ← decodeRegW? w nm1; let cnt ← decodeShift? o2; some (wrap (mk d s cnt))
    | _ => none
  let shxOp (mk : {w : Width} → Reg w → RegOrMem w → Reg w → Operation w) :
      Option DecodedX64Step :=
    if osz == 0 then
      match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0; let s1 ← decodeRmW? w o1
        let nm2 ← o2.reg?; let s2 ← decodeRegW? w nm2; some (wrap (mk d s1 s2))
      | _ => none
    else none
  let regRmOp (mk : {w : Width} → Reg w → RegOrMem w → Operation w) : Option DecodedX64Step :=
    match ops with
    | [o0, o1] => do
      let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
      let s ← decodeRmW? w o1; some (wrap (mk d s))
    | _ => none
  let tgtOp (mk : RelRegOrMem → Operation .W64) : Option DecodedX64Step :=
    if osz == 0 && p66 == 0 && eosz == 3 then
      match ops with
      | [o0] =>
        if o0.lhs == "RELBR" then do
          let disp ← o0.imm?
          some (wrap (w := .W64) (mk (.rel (.int64 (Int64.ofBitVec
            ((BitVec.ofNat dw disp).signExtend 64))))))
        else match o0.reg? with
          | some nm => do let r ← decodeRegW? .W64 nm; some (wrap (w := .W64) (mk (.reg r)))
          | none => do
            let m ← o0.mem?; let a ← decodeAddr? m; some (wrap (w := .W64) (mk (.mem a)))
      | _ => none
    else none
  if ic == "ADD" then binOp .add else if ic == "OR" then binOp .or
  else if ic == "ADC" then binOp .adc else if ic == "SBB" then binOp .sbb
  else if ic == "AND" then binOp .and else if ic == "SUB" then binOp .sub
  else if ic == "XOR" then binOp .xor else if ic == "CMP" then binOp .cmp
  else if ic == "MOV" then binOp .mov else if ic == "TEST" then binOp .test
  else if ic == "NOT" then unOp .not else if ic == "NEG" then unOp .neg
  else if ic == "MUL" then unOp .mul else if ic == "DIV" then unOp .div
  else if ic == "IDIV" then unOp .idiv else if ic == "INC" then unOp .inc
  else if ic == "DEC" then unOp .dec
  else if ic == "ROL" then shOp .rol else if ic == "ROR" then shOp .ror
  else if ic == "SHL" then shOp .shl else if ic == "SHR" then shOp .shr
  else if ic == "SAR" then shOp .sar
  else if ic == "SHLD" then shdOp .shld else if ic == "SHRD" then shdOp .shrd
  else if ic == "SHLX" then shxOp .shlx else if ic == "SARX" then shxOp .sarx
  else if ic == "SHRX" then shxOp .shrx
  else if ic == "POPCNT" then regRmOp .popcnt else if ic == "TZCNT" then regRmOp .tzcnt
  else if ic == "LZCNT" then regRmOp .lzcnt
  else if ic == "ADCX" then (if osz == 0 && p66 == 1 then regRmOp .adcx else none)
  else if ic == "ADOX" then (if osz == 0 && p66 == 0 then regRmOp .adox else none)
  else if ic == "IMUL" then
    match ops with
    | [o0] => do let ⟨_, d⟩ ← decodeRmAny? o0 x.env; some (wrap (.imul1 d))
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
                     let rm ← decodeRmW? w o1; some (wrap (.imul none (.reg d) (.regOrMem rm)))
    | [o0, o1, o2] => do
      let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
      let s1 ← decodeRmW? w o1; let iv ← o2.imm?
      let v ← decodeImmInt64? w (x.env.get "IMM_WIDTH") iv
      some (wrap (.imul (some (.reg d)) s1 (.imm (.int64 v))))
    | _ => none
  else if ic == "MOVSX" || ic == "MOVSXD" then
    match ops with
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨_, d⟩ ← decodeRegAny? nm0
                     let ⟨_, s⟩ ← decodeMovExtSrc? o1 x.env; some (wrap (.movsx (.reg d) s))
    | _ => none
  else if ic == "MOVZX" then
    match ops with
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨_, d⟩ ← decodeRegAny? nm0
                     let ⟨_, s⟩ ← decodeMovExtSrc? o1 x.env; some (wrap (.movzx (.reg d) s))
    | _ => none
  else if ic == "LEA" then
    match ops with
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨_, d⟩ ← decodeRegAny? nm0
                     let m ← o1.mem?; let a ← decodeAddr? m; some (wrap (.lea d a))
    | _ => none
  else if ic == "BSWAP" then
    if osz == 0 then
      match ops with
      | [o0] => do
        let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
        if w == .W32 || w == .W64 then some (wrap (.bswap d)) else none
      | _ => none
    else none
  else if ic == "RORX" then
    if osz == 0 then
      match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
        let s ← decodeRmW? w o1; let n ← o2.imm?
        some (wrap (.rorx d s (.int64 (Int64.ofNat n))))
      | _ => none
    else none
  else if ic == "MULX" then
    if osz == 0 then
      match ops with
      | [o0, o1, o2] => do let nm0 ← o0.reg?; let ⟨w, hi⟩ ← decodeRegAny? nm0
                           let nm1 ← o1.reg?; let lo ← decodeRegW? w nm1
                           let s ← decodeRmW? w o2; some (wrap (.mulx hi lo s))
      | _ => none
    else none
  else if ic == "JMP" then tgtOp .jmp else if ic == "CALL_NEAR" then tgtOp .call
  else if ic == "PUSH" then
    if osz == 0 && eosz == 3 then
      match ops with
      | [o0] => do
        let nm ← o0.reg?; let r ← decodeRegW? .W64 nm; some (wrap (.push (.regOrMem (.reg r))))
      | _ => none
    else none
  else if ic == "POP" then
    if osz == 0 && eosz == 3 then
      match ops with
      | [o0] => do let nm ← o0.reg?; let r ← decodeRegW? .W64 nm; some (wrap (.pop (.reg r)))
      | _ => none
    else none
  else if ic == "RET_NEAR" then
    if osz == 0 && p66 == 0 && eosz == 3 && ops.isEmpty then some (wrap (w := .W64) .ret) else none
  else if ic == "PREFETCHT0" then
    if osz == 0 then
      match ops with
      | [o0] => do let a ← decodeMem? o0; some (wrap (w := .W64) (.prefetch .t0 a))
      | _ => none
    else none
  else if ic == "PREFETCHT1" then
    if osz == 0 then
      match ops with
      | [o0] => do let a ← decodeMem? o0; some (wrap (w := .W64) (.prefetch .t1 a))
      | _ => none
    else none
  else if ic == "NOP" then
    if 1 ≤ x.len && x.len ≤ 9 &&
        (if x.len ≤ 2 then ops.isEmpty
         else match ops with | [o0] => o0.mem?.isSome | _ => false) then
      let p := nopWidths x.len
      some { len := x.len, instr := .regular p.1 p.2 .nop }
    else none
  else match allCondCodes.find? (fun cc => ic == "SET" ++ condIclass cc) with
    | some cc =>
      if osz == 0 then
        match ops with
        | [o0] => do let d ← decodeRmW? .W8 o0; some (wrap (.setcc cc d))
        | _ => none
      else none
    | none => match allCondCodes.find? (fun cc => ic == "CMOV" ++ condIclass cc) with
      | some cc => regRmOp (.cmovcc cc)
      | none => match allCondCodes.find? (fun cc => ic == "J" ++ condIclass cc) with
        | some cc =>
          if osz == 0 && p66 == 0 && eosz == 3 then
            match ops with
            | [o0] => do
              let disp ← o0.imm?
              let rel := Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64)
              some { len := x.len, instr := .regular .W64 .W64 (.jcc cc ""), jccRel? := some rel }
            | _ => none
          else none
        | none => decodeAvxBody x ops osz p66

/-- Core constructive translator from a prefix-validated `XedDecodedInst` to `DecodedX64Step`. -/
@[expose] public def decodeToKrakenBody (x : XedDecodedInst) : Option DecodedX64Step :=
  decodeToKrakenCore x.iclass x (x.ops.filter (fun o => o.vis != "SUPP"))
    (x.env.get "DISP_WIDTH") (x.env.get "OSZ") (x.env.get "PREFIX66") (x.env.get "EOSZ") >>=
    guardDirClean

/-- Constructive pure translator from a verified `XedDecodedInst` to `DecodedX64Step`, gated by
`decodePrefixOk` (`ASZ = 0`, `SEG_OVD = 0`, `LOCK = 0`, exact `REP` per iclass) and per-iclass
`OSZ`/`EOSZ` checks. -/
@[expose] public def decodeToKraken (x : XedDecodedInst) : Option DecodedX64Step :=
  if decodePrefixOk x then decodeToKrakenBody x else none

/-! ## 3. Operational Operand-Cleanliness Invariant -/

private theorem opSpecToRole?_clean (op : XedOpSpec) (env : FieldEnv) {r : OpRole}
    (hr : opSpecToRole? op = some r) :
    let o : XedDecOp :=
      { lhs := op.lhs, rw := op.rw, vis := op.vis, width := op.width
      , reg? := if op.rhs.isEmpty then none else evalOperandNt op.rhs env
      , mem? := if op.lhs == "MEM0" || op.lhs == "AGEN" then some (evalXedMem env) else none
      , imm? := if op.lhs == "IMM0" then some (env.get "UIMM0")
                else if op.lhs == "RELBR" then some (env.get "DISP") else none }
    (o.mem?.isSome → o.reg? = none) ∧
    (o.imm?.isSome → o.reg? = none ∧ o.mem? = none) ∧ (o.lhs == "RELBR" → o.imm?.isSome) := by
  delta opSpecToRole? at hr
  cases h1 : (op.lhs == "MEM0" || op.lhs == "AGEN") with
  | true =>
    rw [h1] at hr
    cases h2 : op.rhs.isEmpty with
    | false => rw [h2] at hr; cases hr
    | true =>
      clear hr
      have hlhs : op.lhs = "MEM0" ∨ op.lhs = "AGEN" := by
        rcases Bool.or_eq_true _ _ |>.mp h1 with h | h
        · exact Or.inl (beq_iff_eq.mp h)
        · exact Or.inr (beq_iff_eq.mp h)
      rcases hlhs with hl | hl <;> (dsimp only; rw [hl]; exact ⟨fun _ => rfl, nofun, nofun⟩)
  | false =>
    rw [h1] at hr
    change (if op.lhs == "IMM0" then (if op.rhs.isEmpty then some .imm else none)
      else if op.lhs == "RELBR" then (if op.rhs.isEmpty then some .relbr else none)
      else _) = some r at hr
    cases h3 : op.lhs == "IMM0" with
    | true =>
      rw [h3] at hr
      cases h2 : op.rhs.isEmpty with
      | false => rw [h2] at hr; cases hr
      | true =>
        clear hr
        dsimp only; rw [beq_iff_eq.mp h3]
        exact ⟨nofun, fun _ => ⟨rfl, rfl⟩, nofun⟩
    | false =>
      rw [h3] at hr
      change (if op.lhs == "RELBR" then (if op.rhs.isEmpty then some .relbr else none)
        else _) = some r at hr
      cases h4 : op.lhs == "RELBR" with
      | true =>
        rw [h4] at hr
        cases h2 : op.rhs.isEmpty with
        | false => rw [h2] at hr; cases hr
        | true =>
          clear hr
          dsimp only
          exact ⟨nofun, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
      | false =>
        clear hr
        dsimp only; rw [h4]
        exact ⟨nofun, nofun, nofun⟩

private theorem collectOpRoles_clean (form : XedForm) (env : FieldEnv) {roles : List OpRole}
    (hcol : collectOpRoles form.operands = some roles) :
    XedOpsClean (evalFormOperands form env) := by
  intro o ho hvis; obtain ⟨op, hopMem, rfl⟩ := List.mem_map.mp ho
  have hmemClean : ∀ (os : List XedOpSpec) {rs}, op ∈ os → collectOpRoles os = some rs →
      op.vis != "SUPP" → ∃ r, opSpecToRole? op = some r := by
    intro os; induction os with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      intro rs hm hcol' hvis'
      change (collectOpRoles tl >>= fun rtl =>
        if hd.vis == "SUPP" then pure rtl
        else opSpecToRole? hd >>= fun r => pure (r :: rtl)) = some rs at hcol'
      cases htl : collectOpRoles tl with
      | none => rw [htl] at hcol'; cases hcol'
      | some rtl =>
        rw [htl] at hcol'
        change (if hd.vis == "SUPP" then some rtl
          else opSpecToRole? hd >>= fun r => some (r :: rtl)) = some rs at hcol'
        rcases List.mem_cons.mp hm with rfl | hmemTl
        · have hvisF : (op.vis == "SUPP") = false := by
            cases hc : op.vis == "SUPP" with
            | false => rfl
            | true => rw [bne, hc] at hvis'; cases hvis'
          rw [hvisF] at hcol'
          cases hr : opSpecToRole? op with
          | none => rw [hr] at hcol'; cases hcol'
          | some r => exact ⟨r, rfl⟩
        · exact ih hmemTl htl hvis'
  exact opSpecToRole?_clean op env (hmemClean form.operands hopMem hcol hvis).choose_spec

/-- Every decoded instruction from `XedDecodes` satisfies `XedOpsClean`. -/
public theorem xedDecodes_opsClean {bytes : ByteArray} {x : XedDecodedInst}
    (hx : XedDecodes bytes x) : XedOpsClean x.ops := by
  obtain ⟨_, _, _, _, _, _, _, _, form, _, _, _, _, _, _, env₂, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hxEq, _, hd, _⟩ := xedDecodes_formCovered hx
  rw [hxEq]; delta extractFormDesc at hd
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, hcol, _⟩ := Option.bind_eq_some_iff.mp hd
  exact collectOpRoles_clean form env₂ hcol

end LeanQbe.T.Amd64.Native
