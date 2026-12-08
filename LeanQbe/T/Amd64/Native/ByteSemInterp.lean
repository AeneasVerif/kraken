module

public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Native.AbiClean

/-!
# x86-64 Decode Completeness, Determinism, and Semantic Equivalence
(`LeanQbe.T.Amd64.Native.ByteSemInterp`)

Pure, arch-isolated (`0` Arm64, `0` legacy `Amd64/Asm/*`, `0` `@[extern]`/`unsafe`, `<= std3`):
1. `decodeXed?_complete` and `xedDecodes_deterministic`: completeness of `decodeXed?` over all
   `292` verbatim Intel XED blocks (`XedDecodes`) and variable-length (`1..15`B) uniqueness.
2. `DecodedX64Step`, `decodeToKraken`, `decodeToKraken_of_decodeRel`, and
   `xedKrakenDecodeRel_deterministic`: constructive Kraken decoding and semantic step equivalence
   preserving `@Kraken.X64.Instr.interp` identically.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std Kraken
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2

/-! ## 1. `decodeXed?_complete` & `xedDecodes_deterministic` -/

private theorem matchPatToks_hasGuard (bytes : ByteArray) {fld : String} {v : Nat}
    (hfld : fld ∉ ["SIB", "SIBSCALE", "SIBINDEX", "SIBBASE", "DISP", "DISP_WIDTH",
      "DF64", "EOSZ", "OSZ", "UIMM0", "IMM_WIDTH"]) :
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
      simp only [matchPatToks] at hmat
      cases htk : takeBits bytes off buf bs.length <;> simp [htk] at hmat
      case some r1 => cases hm : matchBitVals bs r1.1 <;> simp [hm] at hmat
                      exact matchPatToks_hasGuard bytes hfld rest env r1.2.1 r1.2.2 hsafeR
                        (hrest (by intro h; cases h)) hmat
    | capture f bs =>
      have hfne : f ≠ fld := hsafe (.capture f bs) List.mem_cons_self
      simp only [matchPatToks] at hmat
      cases htk : takeBits bytes off buf bs.length <;> simp [htk] at hmat
      case some r1 =>
        cases hm : matchBitVals bs r1.1 <;> simp [hm] at hmat
        case some v1 =>
          have ih := matchPatToks_hasGuard bytes hfld rest (env.set f v1) r1.2.1 r1.2.2
            hsafeR (hrest (by intro h; cases h)) hmat
          rwa [FieldEnv.get_set_ne env hfne.symm v1] at ih
    | guard f op v0 =>
      simp only [matchPatToks] at hmat; split at hmat
      · next hev => rcases List.mem_cons.mp hmem with h | h
                    · cases h; exact evalGuard_eq_iff.mp hev
                    · exact matchPatToks_hasGuard bytes hfld rest env off buf hsafeR h hmat
      · cases hmat
    | nt nm =>
      simp only [matchPatToks] at hmat; split at hmat
      · cases hmat
      · cases he : evalPatternNt bytes off env nm <;> simp [he] at hmat
        case some r1 =>
          exact (evalPatternNt_preserves bytes off env nm hfld he).symm.trans
            (matchPatToks_hasGuard bytes hfld rest r1.1 r1.2 [] hsafeR
              (hrest (by intro h; cases h)) hmat)

private def spaceIsVex : XedSpace → Bool | .vex => true | .legacy => false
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
      ((if d.key.isVex then match scanPatToks {} form.pattern with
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
  have hbiCov := List.all_eq_true.mp (chunkCovAll ci hci) bi (List.mem_range.mpr hbi)
  rw [List.getElem?_eq_getElem hbi] at hbiCov; dsimp only at hbiCov
  cases hlines : ((xedSubsetRawChunks[ci]'hci)[bi]'hbi).2 with
  | nil => simp [hlines] at hbiCov
  | cons a rest =>
    rw [hlines] at hbiCov hblk2; simp only [Bool.and_eq_true] at hbiCov
    have hjn := parseXedBlock_xedJoinLines a rest (by simpa [rawBlockNoNewline] using hbiCov.1)
    rw [hblk2, hjn] at hparse; simp only [hparse] at hbiCov
    have hfiCov := List.all_eq_true.mp hbiCov.2 fi (List.mem_range.mpr hfiLt)
    rw [List.getElem?_eq_getElem hfiLt, hfiEq] at hfiCov
    simp only [checkFormCovered, Bool.and_eq_true] at hfiCov
    rcases hfiCov with ⟨hsafe, hnonOr⟩
    have hsafeM : ∀ t ∈ form.pattern, match t with
        | .capture fld _ => fld ≠ "MODE" ∧ fld ≠ "REX2" | _ => true := fun t ht => by
      cases t with
      | capture fld bs =>
        exact ⟨formPrefixSafe_no_cap form hsafe (k := "MODE") (by decide) (.capture fld bs) ht,
               formPrefixSafe_no_cap form hsafe (k := "REX2") (by decide) (.capture fld bs) ht⟩
      | bits _ | guard _ _ _ | nt _ => rfl
    have hmr := evalSpinePrefix_mode_rex2 hsp
    simp only [matchFormAt, Bool.or_eq_true, bne_iff_ne, ne_eq] at hmatch
    split at hmatch
    · cases hmatch
    · next hspmp =>
      simp only [not_or, Decidable.not_not] at hspmp
      cases hmPat : matchPatToks bytes form.pattern env₁ off₀ [] with
      | none => simp [hmPat] at hmatch
      | some res =>
        rw [hmPat] at hmatch; dsimp only at hmatch
        split at hmatch
        · simp only [Option.some.injEq, Prod.mk.injEq] at hmatch; obtain ⟨rfl, rfl⟩ := hmatch
          rcases Bool.or_eq_true _ _ |>.mp hnonOr with hnon64 | hdescB
          · exact absurd (matchPatToks_non64_false bytes form.pattern env₁ off₀ []
              hsafeM hmr.1 hmr.2 hnon64) (by rw [hmPat]; simp)
          · cases hd : extractFormDesc form with
            | none => simp [hd] at hdescB
            | some d =>
              simp only [hd] at hdescB
              exact ⟨blkIdx, ci, bi, fi, hlt, hci, hbi, forms, form, hfiLt, sp, mp, off₀,
                res.2, env₁, res.1, a, rest, d, hidxEq, hblk2, hjn.trans hparse, hfiEq, hsp,
                hspmp.1, hspmp.2, hmPat, hlen1, hlen15, hlenB, rfl, hsafe, hd, hdescB⟩
        · cases hmatch

private theorem guard_eq_of {fld : String} {v : Nat} {g : XedPatTok}
    (h : (match g with | .guard f .eq n => f == fld && n == v | _ => false) = true) :
    g = .guard fld .eq v := by
  cases g with
  | guard f op n => cases op with
    | eq => simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [h.1, h.2]
    | neq => cases h
  | bits _ | capture _ _ | nt _ => cases h

/-- Completeness of `decodeXed?` against `XedDecodes` (`<= std3`). -/
public theorem decodeXed?_complete {bytes : ByteArray} {x : XedDecodedInst}
    (hx : XedDecodes bytes x) : decodeXed? bytes = some x := by
  obtain ⟨blkIdx, ci, bi, fi, hlt, hci, hbi, forms, form, hfiLt, sp, mp, off₀, len, env₁, env₂,
    a, rest, d, hidxEq, hblk2, hparse, hfiEq, hsp, hspEq1, hmpEq1, hmPat, hlen1, hlen15,
    hlenB, hxEq, hsafe, hd, hdescB⟩ := xedDecodes_formCovered hx
  subst hxEq; simp only [Bool.and_eq_true] at hdescB
  obtain ⟨e, heChunk, heCond⟩ := List.any_eq_true.mp hdescB.2
  simp only [Bool.and_eq_true, beq_iff_eq] at heCond
  have heDesc : e.desc = d := (eqFormDesc_eq_true_iff e.desc d).mp heCond.2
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
  unfold extractFormDesc at hd; simp only [bind, Option.bind] at hd
  cases hscan : scanPatToks {} form.pattern with
  | none => simp [hscan] at hd
  | some stEnd =>
    simp only [hscan] at hd
    cases hcol : collectOpRoles form.operands with
    | none => simp [hcol] at hd
    | some roles =>
      simp only [hcol] at hd
      cases hbad : (!((stEnd.modIs3? == some false) == stEnd.seenModrmNt) ||
          !(form.space == (if stEnd.seenVex then XedSpace.vex else .legacy)) ||
          !(if stEnd.seenVex then
              form.mapNo == stEnd.reqMap?.getD 1 && stEnd.req66?.isNone && !stEnd.reqF3
            else
              form.mapNo == expectedLegacyMap stEnd.opcodes &&
                stEnd.reqMap?.all (· == form.mapNo)) ||
          !(if stEnd.seenVex then
              stEnd.seenVexVl && stEnd.vexVl == (if rolesUseYmm roles then 1 else 0)
            else
              !stEnd.seenVexVl)) with
      | true => simp [hbad] at hd
      | false =>
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hd
        cases hvxnr : (stEnd.reqNoRexB !=
            (!stEnd.seenVex && roles.isEmpty && stEnd.opcodes == [0x90] &&
              form.iclass == "NOP")) with
        | true => simp [hvxnr] at hd
        | false =>
        simp only [hvxnr, Bool.false_eq_true, ↓reduceIte] at hd
        cases himm1 : (stEnd.seenImmune66 !=
            (form.iclass == "ADCX" || form.iclass == "ADOX")) with
        | true => simp [himm1] at hd
        | false =>
        simp only [himm1, Bool.false_eq_true, ↓reduceIte] at hd
        cases himm2 : (stEnd.seenImmune66 &&
            (stEnd.hasDf64 || stEnd.hasForce64 || stEnd.immShape != .none ||
             stEnd.opcodes != [0x0F, 0x38, 0xF6])) with
        | true => simp [himm2] at hd
        | false =>
        simp only [himm2, Bool.false_eq_true, ↓reduceIte] at hd
        cases href1 : (stEnd.seenRefining66 !=
            (rolesHasVec roles && isRefining66Iclass form.iclass)) with
        | true => simp [href1] at hd
        | false =>
        simp only [href1, Bool.false_eq_true, ↓reduceIte] at hd
        cases href2 : (stEnd.seenRefining66 &&
            (stEnd.seenVex || stEnd.hasDf64 || stEnd.hasForce64 ||
             stEnd.immShape == .simmz || stEnd.immShape == .uimmv)) with
        | true => simp [href2] at hd
        | false =>
        simp only [href2, Bool.false_eq_true, ↓reduceIte, Pure.pure, Option.some.injEq] at hd
        rw [← hd] at heDesc hdescB
        have hinvEnd := matchPatToks_scanPatToks_prefix bytes env₁ off₀ form.pattern
          {} stEnd env₁ off₀ hsafeAll ⟨fun _ _ => rfl, Or.inr rfl⟩
          hinv0 (fun _ => by simp) hscan hmPat
        have hmatchE : descMatchesPrefix e.desc (spaceIsVex sp) mp env₁ bytes off₀ = true := by
          rw [heDesc]; unfold descMatchesPrefix; dsimp only
          have hspEq : (if stEnd.seenVex then XedSpace.vex else .legacy) = sp := by
            by_cases hEq : (if stEnd.seenVex then XedSpace.vex else .legacy) = sp
            · exact hEq
            · have hbf : (form.space ==
                  (if stEnd.seenVex then XedSpace.vex else .legacy)) = false := by
                rw [hspEq1]; exact beq_false_of_ne (Ne.symm hEq)
              simp [hbf] at hbad
          have hvisEq : (stEnd.seenVex == spaceIsVex sp) = true := by
            cases hv : stEnd.seenVex <;> cases hspV : sp <;> simp [hv, hspV] at hspEq <;> rfl
          have h66 : stEnd.req66?.all (· == (env₁.get "OSZ" == 1)) = true := by
            cases hq : stEnd.req66? with | none => rfl | some b => simp [hinvEnd.osz_ok b hq]
          have hf3 : (!stEnd.reqF3 || (env₁.get "REP" == 3)) = true := by
            cases hf : stEnd.reqF3 with | false => rfl | true => simp [hinvEnd.rep_f3 hf]
          have hrep0 :
              (if iclassRequiresRep0 form.iclass then env₁.get "REP" == 0 else true) = true := by
            split
            · next hic => have hrep0' := hdescB.1.1.2; rw [hscan] at hrep0'
                          simp only [hic, ↓reduceIte] at hrep0'; simp [hinvEnd.rep_0 hrep0']
            · rfl
          have hrw : stEnd.reqRexW?.all (· == (env₁.get "REXW" == 1)) = true := by
            cases hq : stEnd.reqRexW? with | none => rfl | some b => simp [hinvEnd.rexw_ok b hq]
          have hvpp : (if stEnd.seenVex then
              stEnd.vexPp == env₁.get "VEX_PREFIX" else true) = true := by
            split
            · next hv => have hvppOk := hdescB.1.1.1; rw [hscan] at hvppOk
                         simp only [hv, ↓reduceIte] at hvppOk; simp [hinvEnd.vexpp_ok hvppOk]
            · rfl
          have hvl : (if stEnd.seenVex then
              env₁.get "VL" == (if rolesUseYmm roles then 1 else 0) else true) = true := by
            split
            · next hv =>
              cases hvlB : (stEnd.seenVexVl &&
                  (stEnd.vexVl == if rolesUseYmm roles then 1 else 0)) with
              | false => simp [hv, hvlB] at hbad
              | true =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hvlB
                rw [hinvEnd.vexvl_ok hvlB.1, hvlB.2, beq_self_eq_true]
            · rfl
          have hnovsr : (if stEnd.reqNovsr then
              (env₁.get "VEXDEST3" == 1) && (env₁.get "VEXDEST210" == 7) else true) = true := by
            split
            · next hn =>
              have hg := hdescB.1.2; simp only [hn, ↓reduceIte, Bool.and_eq_true] at hg
              obtain ⟨g3, hm3, hp3⟩ := List.any_eq_true.mp hg.1
              obtain ⟨g2, hm2, hp2⟩ := List.any_eq_true.mp hg.2
              have hg3 : g3 = .guard "VEXDEST3" .eq 1 := by
                split at hp3 <;> first | rfl | cases hp3
              have hg2 : g2 = .guard "VEXDEST210" .eq 7 := by
                split at hp2 <;> first | rfl | cases hp2
              rw [hg3] at hm3; rw [hg2] at hm2
              simp [matchPatToks_hasGuard bytes (by decide) form.pattern env₁ off₀ []
                (fun t hm => formPrefixSafe_no_cap form hsafe (k := "VEXDEST3") (by decide) t hm)
                hm3 hmPat,
                matchPatToks_hasGuard bytes (by decide) form.pattern env₁ off₀ []
                (fun t hm => formPrefixSafe_no_cap form hsafe (k := "VEXDEST210") (by decide) t hm)
                hm2 hmPat]
            · rfl
          rw [hvisEq, beq_iff_eq.mpr hmpEq1, h66, hf3, hrep0, hrw, hvpp, hvl, hnovsr,
            hinvEnd.opcodes_ok]
          simp only [Bool.true_and, Bool.and_eq_true]; refine ⟨?_, ?_⟩
          · cases hs : stEnd.srmBase? with | none => rfl | some base =>
              obtain ⟨b, hrb, hlo, hhi⟩ := hinvEnd.srm_ok base hs; simp [hrb, hlo, hhi]
          · cases hm : stEnd.modIs3? with
            | none => simp [hinvEnd.mod_none_reg hm]
            | some m => obtain ⟨b, hrb, hmEq, hregEq⟩ := hinvEnd.mod_ok m hm
                        cases hr : stEnd.regFixed? <;> simp [hrb, hmEq] <;> simpa [hr] using hregEq
        unfold decodeXed?; rw [hsp]; dsimp only
        change (match allRuleEntries.find? (fun e' =>
            descMatchesPrefix e'.desc (spaceIsVex sp) mp env₁ bytes off₀) with
          | none => none | some e => decodeWithForm (entryBlkIdx e) e.formIdx bytes) = _
        cases hfind : allRuleEntries.find? (fun e' =>
            descMatchesPrefix e'.desc (spaceIsVex sp) mp env₁ bytes off₀) with
        | none => exact absurd (List.find?_eq_none.mp hfind e heAll) (by rw [hmatchE]; simp)
        | some e' =>
          have hid : entryIdEq e e' = true := by
            rcases chunkDisjAll e e' heAll (List.mem_of_find?_eq_some hfind) with heq | hne
            · exact heq
            · have he' := (List.find?_eq_some_iff_append.mp hfind).1
              exact absurd (descsCompat_of_matches hmatchE he') (by simp [hne])
          simp only [entryIdEq, Bool.and_eq_true, beq_iff_eq] at hid
          have hblkIdx : entryBlkIdx e' = blkIdx := by
            simp [entryBlkIdx, ← hid.1.1, ← hid.1.2, heCond.1.1.1, heCond.1.1.2, hidxEq]
          dsimp only; unfold decodeWithForm; rw [hblkIdx, hid.2.symm.trans heCond.1.2]
          split
          · rw [hblk2, hparse]; dsimp only; rw [List.getElem?_eq_getElem hfiLt, hfiEq, hsp]
            simp [matchFormAt, hspEq1, hmpEq1, hmPat, hlen1, hlen15, hlenB]
          · next hnotLt => exact absurd hlt hnotLt

/-- Determinism of `XedDecodes` over all `292` Intel XED blocks (`<= std3`). -/
public theorem xedDecodes_deterministic {bytes : ByteArray} {x₁ x₂ : XedDecodedInst}
    (h₁ : XedDecodes bytes x₁) (h₂ : XedDecodes bytes x₂) : x₁ = x₂ := by
  have hd₁ := decodeXed?_complete h₁; rw [decodeXed?_complete h₂] at hd₁
  exact (Option.some.inj hd₁).symm
/-! ## 2. Constructive Kraken Decoder (`DecodedX64Step` & `decodeToKraken`) -/

/-- Decoded Kraken x86-64 step produced purely from `XedDecodedInst` (zero `Host`/`Labels`). -/
public structure DecodedX64Step where
  len : Nat
  instr : _root_.Instr
  jccRel? : Option Int64 := none
  deriving DecidableEq, Repr

@[expose] public def allRegs64 : List Reg64 :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

@[expose] public def decodeReg64? (nm : String) : Option Reg64 :=
  allRegs64.find? (fun r => regName .W64 r == nm)
@[expose] public def decodeRegAny? (nm : String) : Option (Σ w : Width, Reg w) :=
  [Width.W64, .W32, .W16, .W8].findSome? fun w =>
    (allRegs64.find? (fun r => regName w r == nm)).map fun r => ⟨w, .low r w⟩
@[expose] public def decodeRegW? (w : Width) (nm : String) : Option (Reg w) :=
  match decodeRegAny? nm with
  | some ⟨w', r⟩ => if h : w' = w then some (h ▸ r) else none
  | none => none
@[expose] public def allCondCodes : List CondCode :=
  [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]
@[expose] public def decodeCondCode? (s : String) : Option CondCode :=
  allCondCodes.find? (fun cc => condIclass cc == s)
@[expose] public def decodeScale? : Nat → Option Width
  | 1 => some .W8 | 2 => some .W16 | 4 => some .W32 | 8 => some .W64 | _ => none
@[expose] public def decodeDispInt64? (disp dispWidth : Nat) : Option Int64 :=
  match dispWidth with
  | 0 => some 0
  | 8 => some (Int64.ofBitVec ((BitVec.ofNat 8 disp).signExtend 64))
  | 32 => some (Int64.ofBitVec ((BitVec.ofNat 32 disp).signExtend 64))
  | _ => none
@[expose] public def decodeAddr? (m : XedMem) : Option AddrExpr :=
  match m.base? with
  | some "RIP" =>
    if m.index?.isNone && m.scale == 1 && m.dispWidth == 32 then
      some { base := some .rip, idx := none
             disp := .int64 (Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)) }
    else none
  | some rbStr => do
    let rb ← decodeReg64? rbStr
    let idx? ← match m.index? with | none => some none | some idxStr => do
      let ri ← decodeReg64? idxStr; let sc ← decodeScale? m.scale; some (some ⟨ri, sc⟩)
    let d ← decodeDispInt64? m.disp m.dispWidth
    some { base := some (.reg rb), idx := idx?, disp := .int64 d }
  | none => match m.index? with
    | some idxStr => if m.dispWidth == 32 then do
        let ri ← decodeReg64? idxStr; let sc ← decodeScale? m.scale
        some { base := none, idx := some ⟨ri, sc⟩
               disp := .int64 (Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)) }
      else none
    | none => none
@[expose] public def decodeImmInt64? (w : Width) (immWidth iv : Nat) : Option Int64 :=
  if immWidth == 8 then some (Int64.ofBitVec ((BitVec.ofNat 8 iv).signExtend 64))
  else if w == .W64 && immWidth == 32 then
    some (Int64.ofBitVec ((BitVec.ofNat 32 iv).signExtend 64))
  else if immWidth == w.bits then
    some (Int64.ofBitVec ((BitVec.ofNat w.bits iv).zeroExtend 64))
  else none
@[expose] public def decodeMemWidth? (op : XedDecOp) (env : FieldEnv) : Option Width :=
  if op.width == "b" then some .W8
  else if op.width == "v" then
    match env.get "EOSZ" with | 1 => some .W16 | 2 => some .W32 | 3 => some .W64 | _ => none
  else none
@[expose] public def decodeExtSrcWidth? (op : XedDecOp) (env : FieldEnv) : Option Width :=
  if op.width == "b" then some .W8
  else if op.width == "w" then some .W16
  else if op.width == "d" && env.get "EOSZ" == 3 then some .W32
  else none
@[expose] public def decodeRmWith? (wFn : XedDecOp → FieldEnv → Option Width)
    (op : XedDecOp) (env : FieldEnv) : Option (Σ w : Width, RegOrMem w) :=
  match op.reg? with
  | some nm => (decodeRegAny? nm).map fun ⟨w, r⟩ => ⟨w, .reg r⟩
  | none => op.mem?.bind fun m => do let w ← wFn op env; let a ← decodeAddr? m; some ⟨w, .mem a⟩
@[expose] public def decodeRmAny? (op : XedDecOp) (env : FieldEnv) :
    Option (Σ w : Width, RegOrMem w) := decodeRmWith? decodeMemWidth? op env
@[expose] public def decodeMovExtSrc? (op : XedDecOp) (env : FieldEnv) :
    Option (Σ w : Width, RegOrMem w) := decodeRmWith? decodeExtSrcWidth? op env
@[expose] public def decodeRmW? (w : Width) (op : XedDecOp) : Option (RegOrMem w) :=
  match op.reg? with
  | some nm => .reg <$> decodeRegW? w nm
  | none => .mem <$> (op.mem?.bind decodeAddr?)
@[expose] public def allRegsMm16 : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7,
   .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15]
@[expose] public def decodeXmm? (nm : String) : Option RegMm :=
  allRegsMm16.find? (fun r => xmmRegName r == some nm)
@[expose] public def decodeYmm? (nm : String) : Option RegMm :=
  allRegsMm16.find? (fun r => ymmRegName r == some nm)
@[expose] public def decodeAvxRegAny? (nm : String) : Option (Σ aw : AvxWidth, AvxReg aw) :=
  match decodeXmm? nm with
  | some r => some ⟨.W128, .xmm r⟩
  | none => (decodeYmm? nm).map fun r => ⟨.W256, .ymm r⟩
@[expose] public def decodeAvxRegW? (aw : AvxWidth) (nm : String) : Option (AvxReg aw) :=
  match aw with
  | .W128 => .xmm <$> decodeXmm? nm
  | .W256 => .ymm <$> decodeYmm? nm
  | .W512 => none
@[expose] public def decodeAvxRm? (memW : String) (aw : AvxWidth) (op : XedDecOp) :
    Option (AvxRegOrMem aw) :=
  match op.reg? with
  | some nm => .avx <$> decodeAvxRegW? aw nm
  | none => if op.width == memW then .mem <$> (op.mem?.bind decodeAddr?) else none
@[expose] public def decodeAvx128Rm? (op : XedDecOp) : Option (AvxRegOrMem .W128) :=
  decodeAvxRm? "ps" .W128 op
@[expose] public def decodeVexGprRm? (w : Width) (op : XedDecOp) : Option (RegOrMem w) :=
  match op.reg? with
  | some nm => .reg <$> decodeRegW? w nm
  | none =>
    if op.width == (if w == .W64 then "q" else "d") then .mem <$> (op.mem?.bind decodeAddr?)
    else none
@[expose] public def decodeOpdW? (w : Width) (op : XedDecOp) (env : FieldEnv) :
    Option (Operand w) :=
  match op.imm? with
  | some iv => (decodeImmInt64? w (env.get "IMM_WIDTH") iv).map (.imm ∘ .int64)
  | none => .regOrMem <$> decodeRmW? w op
@[expose] public def decodeShift? (op : XedDecOp) : Option ShiftCountExpr :=
  if op.reg? == some "CL" then some .cl
  else op.imm?.map fun n => .imm8 (.int64 (Int64.ofNat n))

/-- True iff `ic` is one of the 5 x86-64 iclasses whose mandatory refining prefix is `0xF3`
(`REP = 3`). -/
@[expose] public def iclassUsesF3 (ic : String) : Bool :=
  ic == "POPCNT" || ic == "TZCNT" || ic == "LZCNT" || ic == "ADOX" || ic == "MOVDQU"

/-- Upfront legacy-prefix gate matching `XedMatchesKraken.xedPrefixOk`: rejects unchecked
`0x67` (`ASZ`), `FS:`/`GS:`/other segment overrides (`SEG_OVD`), `0xF0` (`LOCK`), and spurious
`0xF2`/`0xF3` (`REP`) prefixes before decoding into Kraken semantics. -/
@[expose] public def decodePrefixOk (x : XedDecodedInst) : Bool :=
  x.env.get "ASZ" == 0 &&
  x.env.get "SEG_OVD" == 0 &&
  x.env.get "LOCK" == 0 &&
  x.env.get "REP" == (if iclassUsesF3 x.iclass then 3 else 0)

/-- Guard checking `dirClean (.instr step.instr)` cleanly without splitting `decodeToKrakenBody`. -/
@[expose] public def guardDirClean (step : DecodedX64Step) : Option DecodedX64Step :=
  if dirClean (.instr step.instr) then some step else none

@[expose] public def decodeAvxPairWidth? (o0 o1 : XedDecOp) : Option AvxWidth :=
  match o0.reg?.bind decodeAvxRegAny? with
  | some ⟨aw, _⟩ => some aw
  | none => (o1.reg?.bind decodeAvxRegAny?).map Sigma.fst

/-- Constructive translator for SIMD-0 SSE4.2 / SHA / AVX / AVX2 instructions. -/
@[expose] public def decodeAvxBody (x : XedDecodedInst) (ops : List XedDecOp)
    (osz p66 : Nat) : Option DecodedX64Step :=
  let mov128 (memW : String) (req66 : Bool)
      (mk : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) : Option DecodedX64Step :=
    if osz == 0 && (!req66 || p66 == 1) then match ops with
      | [o0, o1] => do
        let d ← decodeAvxRm? memW .W128 o0; let s ← decodeAvxRm? memW .W128 o1
        some { len := x.len, instr := .avx .W64 .W128 (mk d s) }
      | _ => none
    else none
  let bin128 (req66 : Bool)
      (mk : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) : Option DecodedX64Step :=
    if osz == 0 && (!req66 || p66 == 1) then match ops with
      | [o0, o1] => do
        let nm0 ← o0.reg?; let rd ← decodeXmm? nm0; let s ← decodeAvxRm? "dq" .W128 o1
        some { len := x.len, instr := .avx .W64 .W128 (mk (.avx (.xmm rd)) s) }
      | _ => none
    else none
  let imm128 (mk : AvxDst .W128 → AvxRegOrMem .W128 → ConstExpr → AvxOperation .W128) :
      Option DecodedX64Step :=
    if osz == 0 && p66 == 1 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let rd ← decodeXmm? nm0; let s ← decodeAvxRm? "dq" .W128 o1
        let n ← o2.imm?
        some { len := x.len,
               instr := .avx .W64 .W128 (mk (.avx (.xmm rd)) s (.int64 (Int64.ofNat n))) }
      | _ => none
    else none
  let vmovPair (mk : {aw : AvxWidth} → AvxDst aw → AvxRegOrMem aw → AvxOperation aw) :
      Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1] => do
        let aw ← decodeAvxPairWidth? o0 o1; let memW := if aw == .W256 then "qq" else "dq"
        let d ← decodeAvxRm? memW aw o0; let s ← decodeAvxRm? memW aw o1
        some { len := x.len, instr := .avx .W64 aw (mk d s) }
      | _ => none
    else none
  let vmovDQ (n : Width) (allowXmmXmm : Bool) : Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1] => match o0.reg?.bind decodeXmm? with
        | some rd => match if allowXmmXmm then o1.reg?.bind decodeXmm? else none with
          | some rs => some { len := x.len, instr := .avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs)) }
          | none => do
            let s ← decodeVexGprRm? n o1
            some { len := x.len, instr := .avx .W64 .W128 (.vmovIn n (.xmm rd) s) }
        | none => do
          let d ← decodeVexGprRm? n o0; let nm1 ← o1.reg?; let rs ← decodeXmm? nm1
          some { len := x.len, instr := .avx .W64 .W128 (.vmovOut n d (.xmm rs)) }
      | _ => none
    else none
  match x.iclass with
  | "MOVAPS" => mov128 "ps" false .movaps | "MOVDQU" => mov128 "dq" false .movdqu
  | "MOVDQA" => mov128 "dq" true .movdqa
  | "PADDD" => bin128 true .paddd | "PSHUFB" => bin128 true .pshufb
  | "SHA256RNDS2" => bin128 false .sha256rnds2 | "SHA256MSG1" => bin128 false .sha256msg1
  | "SHA256MSG2" => bin128 false .sha256msg2
  | "PSHUFD" => imm128 .pshufd | "PALIGNR" => imm128 .palignr | "PBLENDW" => imm128 .pblendw
  | "VMOVUPS" => vmovPair .vmovups | "VMOVDQU" => vmovPair .vmovdqu
  | "VMOVD" => vmovDQ .W32 false | "VMOVQ" => vmovDQ .W64 true
  | "VZEROUPPER" =>
    if osz == 0 && ops.isEmpty then some { len := x.len, instr := .avx .W64 .W128 .vzeroupper }
    else none
  | "VPADDD" =>
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
        let nm1 ← o1.reg?; let r1 ← decodeAvxRegW? aw nm1
        let s2 ← decodeAvxRm? (if aw == .W256 then "qq" else "dq") aw o2
        some { len := x.len, instr := .avx .W64 aw (.vpaddd (.avx rd) (.avx r1) s2) }
      | _ => none
    else none
  | "VPSRLD" =>
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
        let nm1 ← o1.reg?; let rs ← decodeAvxRegW? aw nm1; let n ← o2.imm?
        some { len := x.len,
               instr := .avx .W64 aw (.vpsrld (.avx rd) (.avx rs) (.int64 (Int64.ofNat n))) }
      | _ => none
    else none
  | _ => none

/-- Core constructive translator from a prefix-validated `XedDecodedInst` to `DecodedX64Step`. -/
@[expose] public def decodeToKrakenBody (x : XedDecodedInst) : Option DecodedX64Step :=
  let ops := x.ops.filter (fun o => o.vis != "SUPP")
  let dw := x.env.get "DISP_WIDTH"
  let osz := x.env.get "OSZ"
  let p66 := x.env.get "PREFIX66"
  let eosz := x.env.get "EOSZ"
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
  (match x.iclass with
  | "ADD" => binOp .add | "OR" => binOp .or | "ADC" => binOp .adc | "SBB" => binOp .sbb
  | "AND" => binOp .and | "SUB" => binOp .sub | "XOR" => binOp .xor | "CMP" => binOp .cmp
  | "MOV" => binOp .mov | "TEST" => binOp .test
  | "NOT" => unOp .not | "NEG" => unOp .neg | "MUL" => unOp .mul | "DIV" => unOp .div
  | "IDIV" => unOp .idiv | "INC" => unOp .inc | "DEC" => unOp .dec
  | "ROL" => shOp .rol | "ROR" => shOp .ror | "SHL" => shOp .shl | "SHR" => shOp .shr
  | "SAR" => shOp .sar | "SHLD" => shdOp .shld | "SHRD" => shdOp .shrd
  | "SHLX" => shxOp .shlx | "SARX" => shxOp .sarx | "SHRX" => shxOp .shrx
  | "POPCNT" => regRmOp .popcnt | "TZCNT" => regRmOp .tzcnt | "LZCNT" => regRmOp .lzcnt
  | "ADCX" => if osz == 0 && p66 == 1 then regRmOp .adcx else none
  | "ADOX" => if osz == 0 && p66 == 0 then regRmOp .adox else none
  | "IMUL" => match ops with
    | [o0] => do let ⟨_, d⟩ ← decodeRmAny? o0 x.env; some (wrap (.imul1 d))
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
                     let rm ← decodeRmW? w o1; some (wrap (.imul none (.reg d) (.regOrMem rm)))
    | [o0, o1, o2] => do
      let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
      let s1 ← decodeRmW? w o1; let iv ← o2.imm?
      let v ← decodeImmInt64? w (x.env.get "IMM_WIDTH") iv
      some (wrap (.imul (some (.reg d)) s1 (.imm (.int64 v))))
    | _ => none
  | "MOVSX" | "MOVSXD" => match ops with
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨_, d⟩ ← decodeRegAny? nm0
                     let ⟨_, s⟩ ← decodeMovExtSrc? o1 x.env; some (wrap (.movsx (.reg d) s))
    | _ => none
  | "MOVZX" => match ops with
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨_, d⟩ ← decodeRegAny? nm0
                     let ⟨_, s⟩ ← decodeMovExtSrc? o1 x.env; some (wrap (.movzx (.reg d) s))
    | _ => none
  | "LEA" => match ops with
    | [o0, o1] => do let nm0 ← o0.reg?; let ⟨_, d⟩ ← decodeRegAny? nm0
                     let m ← o1.mem?; let a ← decodeAddr? m; some (wrap (.lea d a))
    | _ => none
  | "BSWAP" =>
    if osz == 0 then
      match ops with
      | [o0] => do
        let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
        if w == .W32 || w == .W64 then some (wrap (.bswap d)) else none
      | _ => none
    else none
  | "RORX" =>
    if osz == 0 then
      match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨w, d⟩ ← decodeRegAny? nm0
        let s ← decodeRmW? w o1; let n ← o2.imm?
        some (wrap (.rorx d s (.int64 (Int64.ofNat n))))
      | _ => none
    else none
  | "MULX" =>
    if osz == 0 then
      match ops with
      | [o0, o1, o2] => do let nm0 ← o0.reg?; let ⟨w, hi⟩ ← decodeRegAny? nm0
                           let nm1 ← o1.reg?; let lo ← decodeRegW? w nm1
                           let s ← decodeRmW? w o2; some (wrap (.mulx hi lo s))
      | _ => none
    else none
  | "JMP" => tgtOp .jmp | "CALL_NEAR" => tgtOp .call
  | "PUSH" =>
    if osz == 0 && eosz == 3 then
      match ops with
      | [o0] => do
        let nm ← o0.reg?; let r ← decodeRegW? .W64 nm; some (wrap (.push (.regOrMem (.reg r))))
      | _ => none
    else none
  | "POP" =>
    if osz == 0 && eosz == 3 then
      match ops with
      | [o0] => do let nm ← o0.reg?; let r ← decodeRegW? .W64 nm; some (wrap (.pop (.reg r)))
      | _ => none
    else none
  | "RET_NEAR" =>
    if osz == 0 && p66 == 0 && eosz == 3 && ops.isEmpty then some (wrap (w := .W64) .ret) else none
  | "PREFETCHT0" =>
    if osz == 0 then
      match ops with
      | [o0] =>
        if o0.mem?.isSome then some (wrap (w := .W64) (.prefetch .t0 ⟨none, none, .int64 0⟩))
        else none
      | _ => none
    else none
  | "PREFETCHT1" =>
    if osz == 0 then
      match ops with
      | [o0] =>
        if o0.mem?.isSome then some (wrap (w := .W64) (.prefetch .t1 ⟨none, none, .int64 0⟩))
        else none
      | _ => none
    else none
  | "NOP" =>
    if 1 ≤ x.len && x.len ≤ 9 &&
        (if x.len ≤ 2 then ops.isEmpty
         else match ops with | [o0] => o0.mem?.isSome | _ => false) then
      some (wrap (w := .W64) (.nop x.len))
    else none
  | "MOVUPS" =>
    if osz == 0 then
      match ops with
      | [o0, o1] => do
        let d ← decodeAvx128Rm? o0
        let s ← decodeAvx128Rm? o1
        some { len := x.len, instr := .avx .W64 .W128 (.movups d s) }
      | _ => none
    else none
  | ic => match allCondCodes.find? (fun cc => ic == "SET" ++ condIclass cc) with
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
        | none => decodeAvxBody x ops osz p66) >>= guardDirClean

/-- Constructive pure translator from a verified `XedDecodedInst` to `DecodedX64Step`, gated by
`decodePrefixOk` (`ASZ = 0`, `SEG_OVD = 0`, `LOCK = 0`, exact `REP` per iclass) and per-iclass
`OSZ`/`EOSZ` checks. -/
@[expose] public def decodeToKraken (x : XedDecodedInst) : Option DecodedX64Step :=
  if decodePrefixOk x then decodeToKrakenBody x else none

/-- Label resolver induced by `dec.jccRel?` for executing `dec.instr` at `pc`. -/
@[expose, instance_reducible] public def decLabels (dec : DecodedX64Step) (pc : Int64) : Labels :=
  ⟨fun _ => dec.jccRel?.map (fun rel => pc + Int64.ofNat dec.len + rel)⟩

/-! ## 3. Semantic Equivalence & Prefix-Free Determinism -/

private theorem decodeReg64?_regName (r : Reg64) : decodeReg64? (regName .W64 r) = some r := by
  cases r <;> rfl
private theorem regName_W64_ne_rip (r : Reg64) : regName .W64 r ≠ "RIP" := by cases r <;> decide
private theorem decodeRegAny?_regName (w : Width) (r : Reg64) :
    decodeRegAny? (regName w r) = some ⟨w, .low r w⟩ := by cases w <;> cases r <;> rfl
private theorem decodeRegW?_of_matches {w : Width} {r : Reg w} {nm : String}
    (h : xedRegMatches r nm) : decodeRegW? w nm = some r := by
  obtain ⟨r64, rfl, rfl⟩ := h; simp [decodeRegW?, decodeRegAny?_regName]
private theorem decodeScale?_bytes (w : Width) : decodeScale? w.bytes = some w := by cases w <;> rfl
private theorem int64_eq_of_bv_eq {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  simpa using congrArg Int64.ofBitVec h
private theorem evalConstInt_interp [Labels] (p : Std.Rco Int64) :
    ∀ {c : ConstExpr} {v : Int}, evalConstInt c = .ok v →
      ConstExpr.interp! c p = Int64.ofBitVec (BitVec.ofInt 64 v)
  | .int64 _, _, h => by
    simp only [evalConstInt, Except.ok.injEq] at h; subst h
    exact int64_eq_of_bv_eq (by simp [ConstExpr.interp!])
  | .add a b, _, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error e => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error e => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; cases h
        exact int64_eq_of_bv_eq (by
          simp [ConstExpr.interp!, evalConstInt_interp p ha, evalConstInt_interp p hb,
            Int64.toBitVec_add])
  | .sub a b, _, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error e => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error e => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; cases h
        exact int64_eq_of_bv_eq (by
          simp [ConstExpr.interp!, evalConstInt_interp p ha, evalConstInt_interp p hb,
            Int64.toBitVec_sub, Int.sub_eq_add_neg, BitVec.sub_eq_add_neg])
  | .label _, _, h | .before_current_instruction, _, h | .after_current_instruction, _, h => by
    dsimp only [evalConstInt] at h; cases h
private def XedOpsClean (ops : List XedDecOp) : Prop :=
  ∀ o ∈ ops, o.vis != "SUPP" → (o.mem?.isSome → o.reg? = none) ∧
    (o.imm?.isSome → o.reg? = none ∧ o.mem? = none) ∧ (o.lhs == "RELBR" → o.imm?.isSome)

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
  unfold opSpecToRole? at hr
  cases h1 : (op.lhs == "MEM0" || op.lhs == "AGEN") with
  | true =>
    rw [h1] at hr; simp only [↓reduceIte] at hr
    cases h2 : op.rhs.isEmpty with
    | false => rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases hr
    | true =>
      clear hr
      have hnoImm : (op.lhs == "IMM0") = false := by
        cases h3 : op.lhs == "MEM0" with
        | true => rw [beq_iff_eq] at h3; simp [h3]
        | false => rw [h3, Bool.false_or] at h1; rw [beq_iff_eq] at h1; simp [h1]
      have hnoRel : (op.lhs == "RELBR") = false := by
        cases h3 : op.lhs == "MEM0" with
        | true => rw [beq_iff_eq] at h3; simp [h3]
        | false => rw [h3, Bool.false_or] at h1; rw [beq_iff_eq] at h1; simp [h1]
      dsimp only; rw [hnoImm, hnoRel]
      refine ⟨?_, ?_, ?_⟩
      · intro _; exact rfl
      · intro h; simp only [↓reduceIte, Bool.false_eq_true] at h; cases h
      · intro h; exact False.elim (Bool.false_ne_true h)
  | false =>
    rw [h1] at hr
    change (if op.lhs == "IMM0" then (if op.rhs.isEmpty then some .imm else none)
      else if op.lhs == "RELBR" then (if op.rhs.isEmpty then some .relbr else none)
      else _) = some r at hr
    cases h3 : op.lhs == "IMM0" with
    | true =>
      rw [h3] at hr; simp only [↓reduceIte] at hr
      cases h2 : op.rhs.isEmpty with
      | false => rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases hr
      | true =>
        clear hr
        have hnoRel : (op.lhs == "RELBR") = false := by
          have hi : op.lhs = "IMM0" := beq_iff_eq.mp h3; simp [hi]
        dsimp only; rw [hnoRel]
        refine ⟨?_, ?_, ?_⟩
        · intro h; simp only [↓reduceIte, Bool.false_eq_true] at h; cases h
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; exact False.elim (Bool.false_ne_true h)
    | false =>
      rw [h3] at hr
      change (if op.lhs == "RELBR" then (if op.rhs.isEmpty then some .relbr else none)
        else _) = some r at hr
      cases h4 : op.lhs == "RELBR" with
      | true =>
        rw [h4] at hr; simp only [↓reduceIte] at hr
        cases h2 : op.rhs.isEmpty with
        | false => rw [h2] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr; cases hr
        | true =>
          clear hr
          refine ⟨?_, ?_, ?_⟩
          · intro h; simp only [↓reduceIte, Bool.false_eq_true] at h; cases h
          · intro _; exact ⟨rfl, rfl⟩
          · intro _; rfl
      | false =>
        clear hr
        refine ⟨?_, ?_, ?_⟩
        · intro h; simp only [↓reduceIte, Bool.false_eq_true] at h; cases h
        · intro h; simp only [↓reduceIte, Bool.false_eq_true] at h; cases h
        · intro h; simp [h4] at h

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
      simp only [collectOpRoles, bind, Option.bind] at hcol'
      cases htl : collectOpRoles tl with
      | none => rw [htl] at hcol'; cases hcol'
      | some rtl =>
        rw [htl] at hcol'; dsimp only at hcol'
        rcases List.mem_cons.mp hm with rfl | hmemTl
        · have hvisF : (op.vis == "SUPP") = false := by cases h : op.vis == "SUPP" <;> simp_all
          simp only [hvisF, Bool.false_eq_true, ↓reduceIte] at hcol'
          cases hr : opSpecToRole? op with
          | none => rw [hr] at hcol'; cases hcol'
          | some r => exact ⟨r, rfl⟩
        · split at hcol'
          · exact ih hmemTl htl hvis'
          · cases hr : opSpecToRole? hd with
            | none => rw [hr] at hcol'; cases hcol'
            | some _ => exact ih hmemTl htl hvis'
  exact opSpecToRole?_clean op env (hmemClean form.operands hopMem hcol hvis).choose_spec

private theorem xedDecodes_opsClean {bytes : ByteArray} {x : XedDecodedInst}
    (hx : XedDecodes bytes x) : XedOpsClean x.ops := by
  obtain ⟨_, _, _, _, _, _, _, _, form, _, _, _, _, _, _, env₂, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hxEq, _, hd, _⟩ := xedDecodes_formCovered hx
  rw [hxEq]; unfold extractFormDesc at hd; simp only [bind, Option.bind] at hd
  cases hscan : scanPatToks {} form.pattern <;> simp [hscan] at hd
  case some _ => cases hcol : collectOpRoles form.operands <;> simp [hcol] at hd
                 exact collectOpRoles_clean form env₂ hcol
private theorem bitVec_truncate_ofInt_aux {n : Nat} (hdvd : (2 ^ n : Int) ∣ 2 ^ 64) (v : Int) :
    (BitVec.ofInt 64 v).truncate n = BitVec.ofInt n v := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have hpos : ∀ k : Nat, (0 : Int) ≤ v % ↑(2 ^ k) := fun k =>
    Int.emod_nonneg v (Int.ofNat_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide))))
  apply Int.ofNat.inj
  change (((v % ↑(2 ^ 64)).toNat % 2 ^ n : Nat) : Int) = ((v % ↑(2 ^ n)).toNat : Int)
  rw [Int.natCast_emod, Int.toNat_of_nonneg (hpos 64), Int.toNat_of_nonneg (hpos n)]
  exact Int.emod_emod_of_dvd v hdvd

private theorem bitVec_truncate_ofInt (w : Width) (v : Int) :
    (BitVec.ofInt 64 v).truncate w.bits = BitVec.ofInt w.bits v := by
  cases w <;> first | exact bitVec_truncate_ofInt_aux (by decide) v | simp
private theorem bitVec_signExtend_truncate_8 (w : Width) (bv : BitVec 8) :
    (bv.signExtend 64).truncate w.bits = bv.signExtend w.bits := by
  cases w <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi; dsimp only [Width.bits] at hi ⊢
    simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, BitVec.getLsbD_signExtend];
    try simp [hi])
private theorem decodeImmInt64?_of_matches [Labels] (p : Std.Rco Int64)
    {w : Width} {immWidth iv : Nat} {c : ConstExpr} (h : xedImmMatches w immWidth iv c) :
    ∃ i, decodeImmInt64? w immWidth iv = some i ∧
      i.toBitVec.truncate w.bits = (ConstExpr.interp! c p).toBitVec.truncate w.bits := by
  rcases h with ⟨v, hev, ⟨rfl, hbv⟩ | ⟨hiw, hbv⟩ | ⟨rfl, rfl, hbv⟩⟩ <;>
    have hc := evalConstInt_interp p hev
  · refine ⟨Int64.ofBitVec ((BitVec.ofNat 8 iv).signExtend 64), by simp [decodeImmInt64?], ?_⟩
    rw [hc]; simp [bitVec_signExtend_truncate_8, hbv, bitVec_truncate_ofInt]
  · cases w <;> simp only [Width.bits] at hiw hbv ⊢ <;> subst hiw
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 8 iv).signExtend 64), by simp [decodeImmInt64?], ?_⟩
      rw [hc, Int64.toBitVec_ofBitVec, bitVec_signExtend_truncate_8 .W8]
      simp [hbv, bitVec_truncate_ofInt .W8 v]
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 16 iv).zeroExtend 64), by simp [decodeImmInt64?], ?_⟩
      rw [hc]; simp [Int64.toBitVec_ofBitVec, hbv, bitVec_truncate_ofInt .W16 v]
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 32 iv).zeroExtend 64),
        by simp [decodeImmInt64?, show (Width.W32 == Width.W64) = false from rfl], ?_⟩
      rw [hc]; simp [Int64.toBitVec_ofBitVec, hbv, bitVec_truncate_ofInt .W32 v]
    · refine ⟨Int64.ofBitVec ((BitVec.ofNat 64 iv).zeroExtend 64), by simp [decodeImmInt64?], ?_⟩
      rw [hc]; simp [hbv]
  · refine ⟨Int64.ofBitVec ((BitVec.ofNat 32 iv).signExtend 64),
      by simp [decodeImmInt64?, show (Width.W64 == Width.W64) = true from rfl], ?_⟩
    rw [hc]; simp [hbv]
private theorem decodeDispInt64?_of_matches [Labels] (p : Std.Rco Int64)
    {c : ConstExpr} {disp dw : Nat} (h : xedDispMatches c disp dw) :
    ∃ d, decodeDispInt64? disp dw = some d ∧ ConstExpr.interp! c p = d := by
  rcases h with ⟨v, hev, ⟨rfl, rfl⟩ | ⟨rfl, h8⟩ | ⟨rfl, h32⟩⟩
  · exact ⟨0, rfl, (evalConstInt_interp p hev).trans (int64_eq_of_bv_eq (by simp))⟩
  · exact ⟨_, rfl, (evalConstInt_interp p hev).trans (int64_eq_of_bv_eq (by simp [h8]))⟩
  · exact ⟨_, rfl, (evalConstInt_interp p hev).trans (int64_eq_of_bv_eq (by simp [h32]))⟩
private theorem decodeRelDisp_interp [L : Labels] {c : ConstExpr} {disp dw : Nat}
    {pc : Int64} {sz : Nat} (hno : noBareRelLabelConst c = true)
    (hrel : match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64) =
          L.label sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧
          (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 v) :
    Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64) =
      ConstExpr.interp! c ⟨pc, pc + Int64.ofNat sz⟩ := by
  cases hc : extractRelLabel? c with
  | none => rw [hc] at hrel; obtain ⟨v, hev, hbv⟩ := hrel
            exact ((evalConstInt_interp _ hev).trans (congrArg Int64.ofBitVec hbv.symm)).symm
  | some sym =>
    rw [hc] at hrel
    cases c with
    | label _ => dsimp only [noBareRelLabelConst] at hno; cases hno
    | sub a1 a2 =>
      cases a1 with
      | label l =>
        cases a2 with
        | after_current_instruction =>
          dsimp only [extractRelLabel?] at hc; cases hc
          simp only [ConstExpr.interp!]; apply int64_eq_of_bv_eq
          change _ = Labels.label! _ at hrel
          rw [← hrel]; simp only [Int64.toBitVec_sub, Int64.toBitVec_add]
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
        | _ => dsimp only [extractRelLabel?] at hc; cases hc
      | _ => dsimp only [extractRelLabel?] at hc; cases hc
    | _ => dsimp only [extractRelLabel?] at hc; cases hc
private theorem decodeAddr?_of_matches [L : Labels] {a : AddrExpr} {m : XedMem}
    {pc : Int64} {sz : Nat} (hno : noBareRelLabelAddr a = true)
    (h : xedMemMatches a m pc sz L.label) :
    ∃ a' d, decodeAddr? m = some a' ∧ a'.base = a.base ∧ a'.idx = a.idx ∧
      a'.disp = .int64 d ∧ d = ConstExpr.interp! a.disp ⟨pc, pc + Int64.ofNat sz⟩ := by
  cases hb : a.base <;> cases hi : a.idx
  · simp only [xedMemMatches, hb, hi] at h
  · next i =>
    simp only [xedMemMatches, hb, hi] at h; rcases h with ⟨hm1, hm2, hm3, _, hm5, v, hev, hbv⟩
    let d := Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)
    exact ⟨{ base := none, idx := some i, disp := .int64 d }, d,
      by simp [decodeAddr?, hm1, hm2, hm3, hm5, decodeReg64?_regName, decodeScale?_bytes, d],
      rfl, rfl, rfl, ((evalConstInt_interp _ hev).trans (congrArg Int64.ofBitVec hbv.symm)).symm⟩
  · next rb => cases rb with
    | reg r =>
      simp only [xedMemMatches, hb, hi] at h; rcases h with ⟨hm1, hm2, hm3, _, hdisp⟩
      obtain ⟨d, hd, hdi⟩ := decodeDispInt64?_of_matches ⟨pc, pc + Int64.ofNat sz⟩ hdisp
      exact ⟨{ base := some (.reg r), idx := none, disp := .int64 d }, d,
        by simp [decodeAddr?, hm1, hm2, regName_W64_ne_rip, decodeReg64?_regName, hd],
        rfl, rfl, rfl, hdi.symm⟩
    | rip =>
      simp only [xedMemMatches, hb, hi] at h; rcases h with ⟨hm1, hm2, hm3, hm4, hrel⟩
      let d := Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)
      exact ⟨{ base := some .rip, idx := none, disp := .int64 d }, d,
        by simp [decodeAddr?, hm1, hm2, hm3, hm4, d], rfl, rfl, rfl,
        decodeRelDisp_interp (by simpa [noBareRelLabelAddr, hb] using hno) hrel⟩
  · next rb i => cases rb with
    | rip => simp only [xedMemMatches, hb, hi] at h
    | reg r =>
      simp only [xedMemMatches, hb, hi] at h; rcases h with ⟨hm1, hm2, hm3, _, hdisp⟩
      obtain ⟨d, hd, hdi⟩ := decodeDispInt64?_of_matches ⟨pc, pc + Int64.ofNat sz⟩ hdisp
      exact ⟨{ base := some (.reg r), idx := some i, disp := .int64 d }, d,
        by simp [decodeAddr?, hm1, hm2, hm3, regName_W64_ne_rip, decodeReg64?_regName,
             decodeScale?_bytes, hd], rfl, rfl, rfl, hdi.symm⟩
private def RmAt (p : Std.Rco Int64) (L : Labels) {w : Width} : RegOrMem w → RegOrMem w → Prop
  | .reg r₁, .reg r₂ => r₁ = r₂
  | .mem a₁, .mem a₂ => a₁.base = a₂.base ∧ a₁.idx = a₂.idx ∧
    ∃ d : Int64, a₁.disp = .int64 d ∧ d = @ConstExpr.interp! L a₂.disp p
  | _, _ => False
private def OpdAt (p : Std.Rco Int64) (L : Labels) {w : Width} : Operand w → Operand w → Prop
  | .regOrMem rm₁, .regOrMem rm₂ => RmAt p L rm₁ rm₂
  | .imm c₁, .imm c₂ => ∃ i : Int64, c₁ = .int64 i ∧
    i.toBitVec.truncate w.bits = (@ConstExpr.interp! L c₂ p).toBitVec.truncate w.bits
  | _, _ => False
private def ShiftAt (p : Std.Rco Int64) (L : Labels) : ShiftCountExpr → ShiftCountExpr → Prop
  | .cl, .cl => True
  | .imm8 c₁, .imm8 c₂ => ∃ i : Int64, c₁ = .int64 i ∧
    i.toBitVec.take 8 = (@ConstExpr.interp! L c₂ p).toBitVec.take 8
  | _, _ => False
private def RelAt (p : Std.Rco Int64) (L : Labels) : RelRegOrMem → RelRegOrMem → Prop
  | .rel c₁, .rel c₂ => ∃ d : Int64, c₁ = .int64 d ∧ d = @ConstExpr.interp! L c₂ p
  | .reg g₁, .reg g₂ => g₁ = g₂
  | .mem a₁, .mem a₂ => a₁.base = a₂.base ∧ a₁.idx = a₂.idx ∧
    ∃ d : Int64, a₁.disp = .int64 d ∧ d = @ConstExpr.interp! L a₂.disp p
  | _, _ => False

private theorem decodeRmWith?_of_matches [L : Labels]
    (wFn : XedDecOp → FieldEnv → Option Width) {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op]) (hno : noBareRelLabelRm rm = true)
    (h : match rm with
      | .reg r => ∃ nm, op.reg? = some nm ∧ ∃ r64, r = .low r64 w ∧ nm = regName w r64
      | .mem a => ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz L.label ∧ wFn op env = some w) :
    ∃ rm', decodeRmWith? wFn op env = some ⟨w, rm'⟩ ∧
      RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | reg r => obtain ⟨nm, hreg, r64, rfl, rfl⟩ := h
             exact ⟨.reg (.low r64 w), by simp [decodeRmWith?, hreg, decodeRegAny?_regName], rfl⟩
  | mem a =>
    obtain ⟨m, hmem, hm, hw⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by simp [hmem])
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hno hm
    exact ⟨.mem a', by simp [decodeRmWith?, hreg0, hmem, hw, ha'], hb, hi, d, hda, hd⟩
private theorem decodeRmAny?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (hno : noBareRelLabelRm rm = true) (h : xedRmMatches rm op env pc sz L.label) :
    ∃ rm', decodeRmAny? op env = some ⟨w, rm'⟩ ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm :=
  decodeRmWith?_of_matches decodeMemWidth? hvis hclean hno (by cases rm with
    | reg _ => exact h | mem _ => obtain ⟨m, hm, hmm, hw⟩ := h; exact ⟨m, hm, hmm, by
        cases w <;> simp_all [xedMemWidthMatches, decodeMemWidth?]⟩)
private theorem decodeRmW?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op]) (hno : noBareRelLabelRm rm = true)
    (h : match rm with | .reg r => ∃ nm, op.reg? = some nm ∧ xedRegMatches r nm
                       | .mem a => ∃ m, op.mem? = some m ∧ xedMemMatches a m pc sz L.label) :
    ∃ rm', decodeRmW? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | reg r => obtain ⟨nm, hreg, hm⟩ := h
             exact ⟨.reg r, by simp [decodeRmW?, hreg, decodeRegW?_of_matches hm], rfl⟩
  | mem a =>
    obtain ⟨m, hmem, hm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by simp [hmem])
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hno hm
    exact ⟨.mem a', by simp [decodeRmW?, hreg0, hmem, ha'], hb, hi, d, hda, hd⟩
private theorem decodeMovExtSrc?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (hno : noBareRelLabelRm rm = true) (h : xedMovExtSrcMatches rm op env pc sz L.label) :
    ∃ rm', decodeMovExtSrc? op env = some ⟨w, rm'⟩ ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm :=
  decodeRmWith?_of_matches decodeExtSrcWidth? hvis hclean hno (by cases rm with
    | reg _ => exact h | mem _ => obtain ⟨m, hm, hmm, hw⟩ := h; exact ⟨m, hm, hmm, by
        cases w <;> simp_all [xedMemSrcWidthMatches, decodeExtSrcWidth?]⟩)
private theorem decodeAnyRmW?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {pc : Int64} {sz : Nat} {env : FieldEnv}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op]) (hno : noBareRelLabelRm rm = true)
    (h : xedRmMatches rm op env pc sz L.label) :
    ∃ rm', decodeRmW? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  refine @decodeRmW?_of_matches L w rm op pc sz hvis hclean hno ?_
  cases rm with | reg _ => exact h | mem _ => obtain ⟨m, hm, hmm, _⟩ := h; exact ⟨m, hm, hmm⟩
private theorem decodeFixedRmW?_of_matches [L : Labels] {w : Width} {rm : RegOrMem w}
    {op : XedDecOp} {pc : Int64} {sz : Nat} {env : FieldEnv}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op]) (hno : noBareRelLabelRm rm = true)
    (h : xedFixedRmMatches rm op env pc sz L.label) :
    ∃ rm', decodeRmW? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  refine @decodeRmW?_of_matches L w rm op pc sz hvis hclean hno ?_
  cases rm with | reg _ => exact h | mem _ => obtain ⟨m, hm, hmm, _⟩ := h; exact ⟨m, hm, hmm⟩
private theorem decodeOpdW?_of_matches [L : Labels] {w : Width} {opd : Operand w}
    {op : XedDecOp} {env : FieldEnv} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (hno : noBareRelLabelOpd opd = true) (h : xedOpdMatches opd op env pc sz L.label) :
    ∃ opd', decodeOpdW? w op env = some opd' ∧ OpdAt ⟨pc, pc + Int64.ofNat sz⟩ L opd' opd := by
  cases opd with
  | regOrMem rm =>
    have himm0 : op.imm? = none := by cases hcl : op.imm? with | none => rfl | some _ =>
      have hbad := (hclean op List.mem_cons_self hvis).2.1 (by simp [hcl])
      cases rm with | reg _ => obtain ⟨_, hr, _⟩ := h; simp [hbad.1] at hr
                    | mem _ => obtain ⟨_, hm, _⟩ := h; simp [hbad.2] at hm
    obtain ⟨rm', hrm', hat⟩ := decodeAnyRmW?_of_matches hvis hclean hno h
    exact ⟨.regOrMem rm', by simp [decodeOpdW?, himm0, hrm'], hat⟩
  | imm c =>
    obtain ⟨iv, himm, hm⟩ := h
    obtain ⟨i, hi, hbv⟩ := decodeImmInt64?_of_matches ⟨pc, pc + Int64.ofNat sz⟩ hm
    exact ⟨.imm (.int64 i), by simp [decodeOpdW?, himm, hi], i, rfl, hbv⟩
private theorem decodeShift?_of_matches [L : Labels] {cnt : ShiftCountExpr}
    {op : XedDecOp} {p : Std.Rco Int64}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op]) (h : xedShiftMatches cnt op) :
    ∃ cnt', decodeShift? op = some cnt' ∧ ShiftAt p L cnt' cnt := by
  cases cnt with
  | cl => exact ⟨.cl, by simp [decodeShift?, show op.reg? = some "CL" from h], trivial⟩
  | imm8 c =>
    obtain ⟨n, hev, _, _, himm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).2.1 (by simp [himm]) |>.1
    refine ⟨.imm8 (.int64 (Int64.ofNat n.toNat)), by simp [decodeShift?, hreg0, himm],
      Int64.ofNat n.toNat, rfl, ?_⟩
    rw [evalConstInt_interp p hev]
    have heq : (Int64.ofNat n.toNat : Int64) = Int64.ofBitVec (BitVec.ofInt 64 n) := by
      apply int64_eq_of_bv_eq; rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofBitVec]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
    rw [heq]

private theorem rm_interp_congr (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} {rm₁ rm₂ : RegOrMem w} (h : RmAt p L₂ rm₁ rm₂)
    (s : MachineData) {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @RegOrMem.interp w L₁ _ rm₁ s p ret₁ = @RegOrMem.interp w L₂ _ rm₂ s p ret₂ := by
  cases rm₁ <;> cases rm₂
  · simp only [RmAt] at h; subst h; exact hret _ _
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    simp only [RegOrMem.interp, AddrExpr.interp, hb, hi, hd1, ConstExpr.interp!, ← hd2]
    congr 1; funext v s'; exact hret v s'
private theorem rm_set_congr (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} {d₁ d₂ : Dst w} (h : RmAt p L₂ d₁ d₂) (s : MachineData)
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} (hret : ∀ s', ret₁ s' = ret₂ s') :
    @MachineData.set w L₁ _ s d₁ v p ret₁ = @MachineData.set w L₂ _ s d₂ v p ret₂ := by
  cases d₁ <;> cases d₂
  · simp only [RmAt] at h; subst h; exact hret _
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    simp only [MachineData.set, AddrExpr.interp, hb, hi, hd1, ConstExpr.interp!, ← hd2]
    congr 1; funext s'; exact hret s'
private theorem opd_interp_congr (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} {o₁ o₂ : Operand w} (h : OpdAt p L₂ o₁ o₂)
    (s : MachineData) {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @Operand.interp w L₁ _ o₁ s p ret₁ = @Operand.interp w L₂ _ o₂ s p ret₂ := by
  cases o₁ <;> cases o₂
  · exact rm_interp_congr L₁ L₂ h s hret
  · cases h
  · cases h
  · rcases h with ⟨i, rfl, hbv⟩; simp only [Operand.interp, ConstExpr.interp!, hbv]; exact hret _ _
private theorem shift_masked_eq (L₁ L₂ : Labels) {p : Std.Rco Int64}
    {s₁ s₂ : ShiftCountExpr} (h : ShiftAt p L₂ s₁ s₂) (st : MachineData) (w : Width) :
    @ShiftCountExpr.interpMasked L₁ s₁ st p w = @ShiftCountExpr.interpMasked L₂ s₂ st p w := by
  cases s₁ <;> cases s₂
  · rfl
  · cases h
  · cases h
  · rcases h with ⟨i, rfl, hbv⟩
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!, hbv]
private theorem rel_interp_congr (L₁ L₂ : Labels) [AddressSize]
    {p : Std.Rco Int64} {r₁ r₂ : RelRegOrMem} (h : RelAt p L₂ r₁ r₂)
    (s : MachineData) {ret₁ ret₂ : BitVec 64 → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @RelRegOrMem.interp L₁ _ r₁ s p ret₁ = @RelRegOrMem.interp L₂ _ r₂ s p ret₂ := by
  cases r₁ <;> cases r₂ <;> try (cases h; done)
  · rcases h with ⟨d, rfl, hd2⟩
    simp only [RelRegOrMem.interp, ConstExpr.interp!, hd2]; exact hret _ _
  · simp only [RelAt] at h; subst h; exact hret _ _
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    simp only [RelRegOrMem.interp, AddrExpr.interp, hb, hi, hd1, ConstExpr.interp!, ← hd2]
    congr 1; funext v s'; exact hret v s'
private inductive BinTag | add | or | adc | sbb | and | sub | xor | cmp | mov | test
private def BinTag.toOp : BinTag → {w : Width} → Dst w → Operand w → Operation w
  | .add => .add | .or => .or | .adc => .adc | .sbb => .sbb | .and => .and
  | .sub => .sub | .xor => .xor | .cmp => .cmp | .mov => .mov | .test => .test
private def BinTag.iclass : BinTag → String
  | .add => "ADD" | .or => "OR" | .adc => "ADC" | .sbb => "SBB" | .and => "AND"
  | .sub => "SUB" | .xor => "XOR" | .cmp => "CMP" | .mov => "MOV" | .test => "TEST"
private theorem binTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width} {p : Std.Rco Int64}
    (t : BinTag) {d₁ d₂ : Dst w} {s₁ s₂ : Operand w} (hd : RmAt p L₂ d₁ d₂) (hs : OpdAt p L₂ s₁ s₂)
    (st : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁ s₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂ s₂) p st next jmp := by
  cases t <;> dsimp only [BinTag.toOp] <;> unfold Operation.interp <;> first
  | (apply opd_interp_congr L₁ L₂ hs; intro a s; apply rm_interp_congr L₁ L₂ hd; intro b s
     exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl))
  | (apply rm_interp_congr L₁ L₂ hd; intro a s; apply opd_interp_congr L₁ L₂ hs; intro b s
     dsimp only; congr 1; funext _; exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl))
  | (apply rm_interp_congr L₁ L₂ hd; intro a s; apply opd_interp_congr L₁ L₂ hs; intro b s; rfl)
  | (apply opd_interp_congr L₁ L₂ hs; intro val s; exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl))
private inductive UnTag | not | neg | mul | imul1 | div | idiv | inc | dec
private def UnTag.toOp : UnTag → {w : Width} → Dst w → Operation w
  | .not => .not | .neg => .neg | .mul => .mul | .imul1 => .imul1
  | .div => .div | .idiv => .idiv | .inc => .inc | .dec => .dec
private def UnTag.iclass : UnTag → String
  | .not => "NOT" | .neg => "NEG" | .mul => "MUL" | .imul1 => "IMUL"
  | .div => "DIV" | .idiv => "IDIV" | .inc => "INC" | .dec => "DEC"
private theorem unTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width} {p : Std.Rco Int64}
    (t : UnTag) {d₁ d₂ : Dst w} (hd : RmAt p L₂ d₁ d₂) (st : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂) p st next jmp := by
  cases t <;> dsimp only [UnTag.toOp] <;> unfold Operation.interp <;> (
    apply rm_interp_congr L₁ L₂ hd; intro _ s
    first | exact rm_set_congr L₁ L₂ hd _ _ (fun _ => rfl) | rfl)
private inductive ShTag | rol | ror | shl | shr | sar
private def ShTag.toOp : ShTag → {w : Width} → Dst w → ShiftCountExpr → Operation w
  | .rol => .rol | .ror => .ror | .shl => .shl | .shr => .shr | .sar => .sar
private def ShTag.iclass : ShTag → String
  | .rol => "ROL" | .ror => "ROR" | .shl => "SHL" | .shr => "SHR" | .sar => "SAR"
private theorem shTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width} {p : Std.Rco Int64}
    (t : ShTag) {d₁ d₂ : Dst w} {c₁ c₂ : ShiftCountExpr} (hd : RmAt p L₂ d₁ d₂)
    (hc : ShiftAt p L₂ c₁ c₂) (st : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁ c₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂ c₂) p st next jmp := by
  have hundef : ∀ {α : Type} [NondetSupportingType α] (P Q : α → Effects),
      (∀ x, P x = Q x) → Effects.undefined P = Effects.undefined Q :=
    fun _ _ h => congrArg Effects.undefined (funext h)
  have hset : ∀ (s : MachineData) (v : w.type),
      @MachineData.set w L₁ _ s d₁ v p next = @MachineData.set w L₂ _ s d₂ v p next :=
    fun s v => rm_set_congr L₁ L₂ hd s v (fun _ => rfl)
  cases t <;> dsimp only [ShTag.toOp] <;> unfold Operation.interp <;>
    (apply rm_interp_congr L₁ L₂ hd; intro a s; simp only [shift_masked_eq L₁ L₂ hc]
     split <;> try exact hset _ _)
  · split <;> first | exact hset _ _ | exact hundef _ _ fun _ => hset _ _
  · split <;> first | exact hset _ _ | exact hundef _ _ fun _ => hset _ _
  all_goals refine hundef _ _ fun _ => ?_
  all_goals
    try (by_cases hlt : @ShiftCountExpr.interpMasked L₂ c₂ s p w < w.bits <;>
         by_cases h1 : (@ShiftCountExpr.interpMasked L₂ c₂ s p w == 1) = true <;>
         simp only [hlt, h1, ↓reduceIte, Bool.false_eq_true] <;> first
         | exact hset _ _ | exact hundef _ _ fun _ => hset _ _
         | exact hundef _ _ fun _ => hundef _ _ fun _ => hset _ _)

private inductive ShdTag | shld | shrd
private def ShdTag.toOp : ShdTag → {w : Width} → Dst w → Reg w → ShiftCountExpr → Operation w
  | .shld => .shld | .shrd => .shrd

private theorem shdTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} (t : ShdTag) {d₁ d₂ : Dst w} (src : Reg w) {c₁ c₂ : ShiftCountExpr}
    (hd : RmAt p L₂ d₁ d₂) (hc : ShiftAt p L₂ c₁ c₂)
    (st : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d₁ src c₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d₂ src c₂) p st next jmp := by
  have hset : ∀ (s : MachineData) (v : w.type),
      @MachineData.set w L₁ _ s d₁ v p next = @MachineData.set w L₂ _ s d₂ v p next :=
    fun s v => rm_set_congr L₁ L₂ hd s v (fun _ => rfl)
  cases t <;> dsimp only [ShdTag.toOp] <;> unfold Operation.interp <;> (
    apply rm_interp_congr L₁ L₂ hd; intro a s; congr 1; funext b s
    simp only [shift_masked_eq L₁ L₂ hc]
    by_cases h0 : (@ShiftCountExpr.interpMasked L₂ c₂ s p w == 0) = true
    · simp only [h0, ↓reduceIte]; exact hset _ _
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : @ShiftCountExpr.interpMasked L₂ c₂ s p w > w.bits
      · simp only [hgt, ↓reduceIte]; exact congrArg Effects.undefined (funext fun _ =>
          congrArg Effects.undefined (funext fun _ => hset _ _))
      · simp only [hgt, ↓reduceIte]; refine congrArg Effects.undefined (funext fun _ => ?_)
        by_cases h1 : (@ShiftCountExpr.interpMasked L₂ c₂ s p w == 1) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true]
        · exact hset _ _
        · exact congrArg Effects.undefined (funext fun _ => hset _ _))

private inductive ShxTag | shlx | sarx | shrx
private def ShxTag.toOp : ShxTag → {w : Width} → Reg w → RegOrMem w → Reg w → Operation w
  | .shlx => .shlx | .sarx => .sarx | .shrx => .shrx

private theorem shxTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} (t : ShxTag) (d : Reg w) {s₁ s₂ : RegOrMem w} (src2 : Reg w)
    (hs : RmAt p L₂ s₁ s₂) (st : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d s₁ src2) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d s₂ src2) p st next jmp := by
  cases t <;> dsimp only [ShxTag.toOp] <;> unfold Operation.interp <;>
    (cases w <;> first | rfl | (apply rm_interp_congr L₁ L₂ hs; intro a s; rfl))

private inductive RegRmTag | popcnt | tzcnt | lzcnt | adcx | adox | cmovcc (cc : CondCode)
private def RegRmTag.toOp : RegRmTag → {w : Width} → Reg w → RegOrMem w → Operation w
  | .popcnt => .popcnt | .tzcnt => .tzcnt | .lzcnt => .lzcnt
  | .adcx => .adcx | .adox => .adox | .cmovcc cc => .cmovcc cc

private theorem regRmTag_interp_eq (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} (t : RegRmTag) (d : Reg w) {s₁ s₂ : RegOrMem w}
    (hs : RmAt p L₂ s₁ s₂) (st : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L₁ _ w (t.toOp d s₁) p st next jmp =
      @Operation.interp L₂ _ w (t.toOp d s₂) p st next jmp := by
  cases t <;> dsimp only [RegRmTag.toOp] <;> unfold Operation.interp <;>
    first | (cases w <;> first | rfl | (apply rm_interp_congr L₁ L₂ hs; intro a s; rfl))
          | (apply rm_interp_congr L₁ L₂ hs; intro a s; rfl)

private theorem op_clean_of_filter {ops : List XedDecOp} (hc : XedOpsClean ops)
    {o : XedDecOp} (hm : o ∈ ops.filter (fun o => o.vis != "SUPP")) :
    (o.vis != "SUPP") = true ∧ XedOpsClean [o] := by
  obtain ⟨ho, hv⟩ := List.mem_filter.mp hm
  exact ⟨hv, fun o' h => by simp only [List.mem_singleton] at h; exact h ▸ hc _ ho⟩

private theorem instr_regular_congr (L₁ L₂ : Labels) {w : Width} {op₁ op₂ : Operation w}
    {st : MachineData} {p : Std.Rco Int64}
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (h : @Operation.interp L₁ ⟨.W64⟩ w op₁ p st next jmp =
      @Operation.interp L₂ ⟨.W64⟩ w op₂ p st next jmp) :
    @Instr.interp L₁ (.regular .W64 w op₁) st p next jmp =
      @Instr.interp L₂ (.regular .W64 w op₂) st p next jmp := by
  dsimp only [Instr.interp]; congr 1; funext _; exact h

private theorem decBin (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : BinTag) {d : Dst w} {s : Operand w}
    (hic : x.iclass = t.iclass) (hno : (noBareRelLabelRm d && noBareRelLabelOpd s) = true)
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label)
    (hso : xedOpdMatches s o1 x.env pc x.len L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨hnd, hns⟩ := Bool.and_eq_true _ _ |>.mp hno
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hnd hdo
  obtain ⟨s', hs', hsa⟩ := decodeOpdW?_of_matches hc1.1 hc1.2 hns hso
  refine ⟨{ len := x.len, instr := .regular .W64 w (t.toOp d' s') }, ?_, rfl, fun st _ _ =>
    instr_regular_congr _ L (@binTag_interp_eq _ L ⟨.W64⟩ w _ t d' d s' s hda hsa st _ _)⟩
  cases t <;> (dsimp only [BinTag.iclass] at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops]
               simp [bind, Option.bind, hd', hs']; rfl)
private theorem decUn (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : UnTag) {d : Dst w} (hic : x.iclass = t.iclass)
    (hnd : noBareRelLabelRm d = true) {o0 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d)) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hnd hdo
  refine ⟨{ len := x.len, instr := .regular .W64 w (t.toOp d') }, ?_, rfl, fun st _ _ =>
    instr_regular_congr _ L (@unTag_interp_eq _ L ⟨.W64⟩ w _ t d' d hda st _ _)⟩
  cases t <;> (dsimp only [UnTag.iclass] at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops]
               simp [bind, Option.bind, hd']; rfl)
private theorem decSh (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : ShTag) {d : Dst w} {cnt : ShiftCountExpr}
    (hic : x.iclass = t.iclass) (hnd : noBareRelLabelRm d = true) {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label) (hco : xedShiftMatches cnt o1) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d cnt)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hnd hdo
  obtain ⟨cnt', hc', hca⟩ :=
    @decodeShift?_of_matches L cnt o1 ⟨pc, pc + Int64.ofNat x.len⟩ hc1.1 hc1.2 hco
  refine ⟨{ len := x.len, instr := .regular .W64 w (t.toOp d' cnt') }, ?_, rfl, fun st _ _ =>
    instr_regular_congr _ L (@shTag_interp_eq _ L ⟨.W64⟩ w _ t d' d cnt' cnt hda hca st _ _)⟩
  cases t <;> (dsimp only [ShTag.iclass] at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops]
               simp [bind, Option.bind, hd', hc']; rfl)
private theorem decShd (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : ShdTag) {d : Dst w} {s : Reg w} {cnt : ShiftCountExpr}
    (hic : x.iclass = match t with | .shld => "SHLD" | .shrd => "SHRD")
    (hnd : noBareRelLabelRm d = true) {o0 o1 o2 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hdo : xedRmMatches d o0 x.env pc x.len L.label)
    (hm1 : ∃ nm, o1.reg? = some nm ∧ xedRegMatches s nm) (hco : xedShiftMatches cnt o2) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d s cnt)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc2 := op_clean_of_filter hc
    (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨nm1, hreg1, hm1'⟩ := hm1
  obtain ⟨d', hd', hda⟩ := decodeRmAny?_of_matches hc0.1 hc0.2 hnd hdo
  obtain ⟨cnt', hc', hca⟩ :=
    @decodeShift?_of_matches L cnt o2 ⟨pc, pc + Int64.ofNat x.len⟩ hc2.1 hc2.2 hco
  refine ⟨{ len := x.len, instr := .regular .W64 w (t.toOp d' s cnt') }, ?_, rfl, fun st _ _ =>
    instr_regular_congr _ L (@shdTag_interp_eq _ L ⟨.W64⟩ w _ t d' d s cnt' cnt hda hca st _ _)⟩
  cases t <;> (dsimp only at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops]
               simp [bind, Option.bind, hd', hreg1, decodeRegW?_of_matches hm1', hc']; rfl)
private theorem decShx (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (hc : XedOpsClean x.ops) (t : ShxTag) {d : Reg w} {s1 : RegOrMem w} {s2 : Reg w}
    (hic : x.iclass = match t with | .shlx => "SHLX" | .sarx => "SARX" | .shrx => "SHRX")
    (hosz : x.env.get "OSZ" = 0)
    (hns : noBareRelLabelRm s1 = true) {o0 o1 o2 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm)
    (hs1 : xedFixedRmMatches s1 o1 x.env pc x.len L.label)
    (hm2 : ∃ nm, o2.reg? = some nm ∧ xedRegMatches s2 nm) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d s1 s2)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨nm0, hr0, r0, rfl, rfl⟩ := hm0; obtain ⟨nm2, hr2, hm2'⟩ := hm2
  obtain ⟨s1', hs1', hsa⟩ :=
    @decodeFixedRmW?_of_matches L w s1 o1 pc x.len x.env hc1.1 hc1.2 hns hs1
  refine ⟨{ len := x.len, instr := .regular .W64 w (t.toOp (.low r0 w) s1' s2) }, ?_, rfl,
    fun st _ _ => instr_regular_congr _ L
      (@shxTag_interp_eq _ L ⟨.W64⟩ w _ t (.low r0 w) s1' s1 s2 hsa st _ _)⟩
  cases t <;> (dsimp only at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz]
               simp [bind, Option.bind, hr0, decodeRegAny?_regName w r0, hs1', hr2,
                 decodeRegW?_of_matches hm2']; rfl)
private theorem decRegRm (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (t : RegRmTag) {d : Reg w} {s : RegOrMem w}
    (hic : x.iclass = match t with
      | .popcnt => "POPCNT" | .tzcnt => "TZCNT" | .lzcnt => "LZCNT"
      | .adcx => "ADCX" | .adox => "ADOX" | .cmovcc cc => "CMOV" ++ condIclass cc)
    (hosz : match t with
      | .adcx => x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 1
      | .adox => x.env.get "OSZ" = 0 ∧ x.env.get "PREFIX66" = 0
      | _ => True)
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedRegMatches d nm)
    (hs : ∃ s', decodeRmW? w o1 = some s' ∧ RmAt ⟨pc, pc + Int64.ofNat x.len⟩ L s' s) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w (t.toOp d s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, r0, rfl, rfl⟩ := hm0; obtain ⟨s', hs', hsa⟩ := hs
  refine ⟨{ len := x.len, instr := .regular .W64 w (t.toOp (.low r0 w) s') }, ?_, rfl,
    fun st _ _ => instr_regular_congr _ L
      (@regRmTag_interp_eq _ L ⟨.W64⟩ w _ t (.low r0 w) s' s hsa st _ _)⟩
  cases t with
  | cmovcc cc => cases cc <;> (
    dsimp only [condIclass] at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops]
    simp only [bind, Option.bind, hr0, decodeRegAny?_regName w r0, hs']; rfl)
  | popcnt | tzcnt | lzcnt =>
    dsimp only at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops]
    simp [bind, Option.bind, hr0, decodeRegAny?_regName w r0, hs']; rfl
  | adcx | adox =>
    dsimp only at hic hosz; dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz.1, hosz.2]
    simp [bind, Option.bind, hr0, decodeRegAny?_regName w r0, hs']; rfl
private theorem decExt (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64}
    (isZx : Bool) (hc : XedOpsClean x.ops) {r0 : Reg w} {wSrc : Width} {s : RegOrMem wSrc}
    (hic : x.iclass = if isZx then "MOVZX" else (if wSrc == .W32 then "MOVSXD" else "MOVSX"))
    (hns : noBareRelLabelRm s = true) {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hd : ∃ nm, o0.reg? = some nm ∧ xedRegMatches r0 nm)
    (hs : xedMovExtSrcMatches s o1 x.env pc x.len L.label) :
    let op : Operation w := if isZx then .movzx (.reg r0) s else .movsx (.reg r0) s
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 w op) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, r0, rfl, rfl⟩ := hd
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := decodeMovExtSrc?_of_matches hc1.1 hc1.2 hns hs
  cases isZx <;> dsimp only at hic ⊢
  · have hmw : x.iclass = "MOVSXD" ∨ x.iclass = "MOVSX" := by rw [hic]; cases wSrc <;> simp
    refine ⟨{ len := x.len, instr := .regular .W64 w (.movsx (.reg (.low r0 w)) s') },
      ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
        dsimp only [Operation.interp]
        exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun _ _ => rfl))⟩
    rcases hmw with h1 | h1 <;> (
      dsimp only [decodeToKrakenBody]; rw [h1, hops]
      simp [bind, Option.bind, hr0, decodeRegAny?_regName, hs']; rfl)
  · refine ⟨{ len := x.len, instr := .regular .W64 w (.movzx (.reg (.low r0 w)) s') },
      ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
        dsimp only [Operation.interp]
        exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun _ _ => rfl))⟩
    dsimp only [decodeToKrakenBody]; rw [hic, hops]
    simp [bind, Option.bind, hr0, decodeRegAny?_regName, hs']; rfl
private theorem decJmp (L : Labels) {x : XedDecodedInst} {pc : Int64} (isCall : Bool)
    (tgt : RelRegOrMem) (hic : x.iclass = if isCall then "CALL_NEAR" else "JMP")
    (hosz : x.env.get "OSZ" = 0) (hp66 : x.env.get "PREFIX66" = 0) (heosz : x.env.get "EOSZ" = 3)
    (hc : XedOpsClean x.ops) (hno : match tgt with
      | .rel c => noBareRelLabelConst c = true
      | .mem a => noBareRelLabelAddr a = true | .reg _ => True)
    (hm : match tgt with
      | .rel c => ∃ o0, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] ∧
          xedRelMatches c o0 (x.env.get "DISP_WIDTH") pc x.len L.label
      | .reg r => ∃ o0 nm, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] ∧
          o0.reg? = some nm ∧ xedRegMatches r nm
      | .mem a => ∃ o0 m, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] ∧
          o0.mem? = some m ∧ xedMemMatches a m pc x.len L.label) :
    let op : Operation .W64 := if isCall then .call tgt else .jmp tgt
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 .W64 op) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  let mkOp : RelRegOrMem → Operation .W64 := fun t => if isCall then .call t else .jmp t
  have hrelF : ∀ {o0 : XedDecOp}, x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") = [o0] →
      o0.imm? = none → (o0.lhs == "RELBR") = false := fun {o0} hops himm0 => by
    have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
    cases hl : o0.lhs == "RELBR"
    · rfl
    · have hne := hc0.2 o0 List.mem_cons_self hc0.1 |>.2.2 hl; simp [himm0] at hne
  have himmF : ∀ {o0 : XedDecOp}, o0 ∈ x.ops.filter (fun o : XedDecOp => o.vis != "SUPP") →
      (o0.reg?.isSome ∨ o0.mem?.isSome) → o0.imm? = none := fun {o0} hm hrm => by
    have hc0 := op_clean_of_filter hc hm; cases hi : o0.imm?
    · rfl
    · have hb := hc0.2 o0 List.mem_cons_self hc0.1 |>.2.1 (by simp [hi])
      rcases hrm with hr | hm' <;> simp_all
  cases tgt with
  | rel c =>
    obtain ⟨o0, hops, hlhs, _, disp, himm, hrel⟩ := hm; have hd := decodeRelDisp_interp hno hrel
    let rel := Int64.ofBitVec ((BitVec.ofNat (x.env.get "DISP_WIDTH") disp).signExtend 64)
    let dec : DecodedX64Step :=
      { len := x.len, instr := .regular .W64 .W64 (mkOp (.rel (.int64 rel))) }
    refine ⟨dec, ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
      cases isCall <;> (
        dsimp only [mkOp]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Operation.interp]
        apply @rel_interp_congr (decLabels dec pc) L ⟨.W64⟩ ⟨pc, pc + Int64.ofNat x.len⟩
          (.rel (.int64 rel)) (.rel c) ⟨rel, rfl, hd⟩ st; exact fun _ _ => rfl))⟩
    cases isCall <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hic
      dsimp only [dec, mkOp, decodeToKrakenBody]; rw [hic, hops, hosz, hp66, heosz]
      simp [bind, Option.bind, hlhs, himm]; rfl)
  | reg r =>
    obtain ⟨o0, nm, hops, hr0, hm0⟩ := hm
    have hlhs := hrelF hops (himmF (hops ▸ List.mem_cons_self) (Or.inl (by simp [hr0])))
    refine ⟨{ len := x.len, instr := .regular .W64 .W64 (mkOp (.reg r)) }, ?_, rfl,
      fun _ _ _ => by cases isCall <;> rfl⟩
    cases isCall <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hic
      dsimp only [mkOp, decodeToKrakenBody]; rw [hic, hops, hosz, hp66, heosz]
      simp [bind, Option.bind, hlhs, hr0, decodeRegW?_of_matches hm0]; rfl)
  | mem a =>
    obtain ⟨o0, m, hops, hmem, hm'⟩ := hm
    have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
    have hreg0 : o0.reg? = none := hc0.2 o0 List.mem_cons_self hc0.1 |>.1 (by simp [hmem])
    have hlhs := hrelF hops (himmF (hops ▸ List.mem_cons_self) (Or.inr (by simp [hmem])))
    obtain ⟨a', da, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hno hm'
    let dec : DecodedX64Step := { len := x.len, instr := .regular .W64 .W64 (mkOp (.mem a')) }
    refine ⟨dec, ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
      cases isCall <;> (
        dsimp only [mkOp]; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Operation.interp]
        apply @rel_interp_congr (decLabels dec pc) L ⟨.W64⟩ ⟨pc, pc + Int64.ofNat x.len⟩
          (.mem a') (.mem a) ⟨hb, hi, da, hda, hd⟩ st; exact fun _ _ => rfl))⟩
    cases isCall <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at hic
      dsimp only [dec, mkOp, decodeToKrakenBody]; rw [hic, hops, hosz, hp66, heosz]
      simp [bind, Option.bind, hlhs, hreg0, hmem, ha']; rfl)
private theorem decPushPop (L : Labels) (pc : Int64) {x : XedDecodedInst} (isPop : Bool)
    (r : Reg .W64) (hic : x.iclass = if isPop then "POP" else "PUSH")
    (hosz : x.env.get "OSZ" = 0) (heosz : x.env.get "EOSZ" = 3)
    {o0 : XedDecOp} {nm : String} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    (hr0 : o0.reg? = some nm) (hm0 : xedRegMatches r nm) :
    let op : Operation .W64 := if isPop then .pop (.reg r) else .push (.regOrMem (.reg r))
    let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp, @Instr.interp (decLabels dec pc) dec.instr st p next jmp =
        @Instr.interp L (.regular .W64 .W64 op) st p next jmp := by
  cases isPop <;> dsimp only at hic ⊢
  · refine ⟨{ len := x.len, instr := .regular .W64 .W64 (.push (.regOrMem (.reg r))) },
      ?_, rfl, fun _ _ _ => rfl⟩
    dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz, heosz]
    simp [bind, Option.bind, hr0, decodeRegW?_of_matches hm0]; rfl
  · refine ⟨{ len := x.len, instr := .regular .W64 .W64 (.pop (.reg r)) },
      ?_, rfl, fun _ _ _ => rfl⟩
    dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz, heosz]
    simp [bind, Option.bind, hr0, decodeRegW?_of_matches hm0]; rfl
private theorem decImul2 (L : Labels) {x : XedDecodedInst} {w : Width} {pc : Int64} (r0 : Reg64)
    {dst? : Option (RegOrMem w)} (hdst : dst? = none ∨ dst? = some (.reg (.low r0 w)))
    {src2 s' : Operand w} (hsa : OpdAt ⟨pc, pc + Int64.ofNat x.len⟩ L s' src2)
    (hdec : decodeToKrakenBody x = some
      { len := x.len, instr := .regular .W64 w (.imul dst? (.reg (.low r0 w)) s') }) :
    let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp, @Instr.interp (decLabels dec pc) dec.instr st p next jmp =
        @Instr.interp L (.regular .W64 w (.imul none (.reg (.low r0 w)) src2)) st p next jmp :=
  ⟨_, hdec, rfl, fun st _ _ => instr_regular_congr _ L (by
    rcases hdst with rfl | rfl <;> (
      dsimp only [Operation.interp]
      apply @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ w ⟨pc, pc + Int64.ofNat x.len⟩
        (.reg (.low r0 w)) (.reg (.low r0 w)) rfl
      intro _ s; exact @opd_interp_congr (decLabels _ pc) L ⟨.W64⟩ w
        ⟨pc, pc + Int64.ofNat x.len⟩ s' src2 hsa s _ _ (fun _ _ => rfl)))⟩

private def AvxRmAt (p : Std.Rco Int64) (L : Labels) {aw : AvxWidth} :
    AvxRegOrMem aw → AvxRegOrMem aw → Prop
  | .avx r₁, .avx r₂ => r₁ = r₂
  | .mem a₁, .mem a₂ => a₁.base = a₂.base ∧ a₁.idx = a₂.idx ∧
    ∃ d : Int64, a₁.disp = .int64 d ∧ d = @ConstExpr.interp! L a₂.disp p
  | _, _ => False

private theorem decodeXmm?_of_matches {r : RegMm} {nm : String}
    (h : xedXmmRegMatches r nm) : decodeXmm? nm = some r := by
  cases r <;> (dsimp only [xedXmmRegMatches, xmmRegName, regMmIndex] at h; simp [xmmNames] at h) <;>
    subst h <;> rfl

private theorem decodeYmm?_of_matches {r : RegMm} {nm : String}
    (h : xedYmmRegMatches r nm) : decodeYmm? nm = some r := by
  cases r <;> (dsimp only [xedYmmRegMatches, ymmRegName, regMmIndex] at h; simp [ymmNames] at h) <;>
    subst h <;> rfl

private theorem decodeXmm?_of_ymm {r : RegMm} {nm : String}
    (h : xedYmmRegMatches r nm) : decodeXmm? nm = none := by
  cases r <;> (dsimp only [xedYmmRegMatches, ymmRegName, regMmIndex] at h; simp [ymmNames] at h) <;>
    subst h <;> rfl

private theorem decodeXmm?_regName_none (w : Width) (r : Reg64) :
    decodeXmm? (regName w r) = none := by
  cases w <;> cases r <;> rfl

private theorem decodeAvxRegAny?_of_matches {aw : AvxWidth} {r : AvxReg aw} {nm : String}
    (h : xedAvxRegMatches r nm) : decodeAvxRegAny? nm = some ⟨aw, r⟩ := by
  cases r with
  | xmm m => simp [decodeAvxRegAny?, decodeXmm?_of_matches h]
  | ymm m => simp [decodeAvxRegAny?, decodeXmm?_of_ymm h, decodeYmm?_of_matches h]
  | zmm _ => exact False.elim h

private theorem decodeAvxRegW?_of_matches {aw : AvxWidth} {r : AvxReg aw} {nm : String}
    (h : xedAvxRegMatches r nm) : decodeAvxRegW? aw nm = some r := by
  cases r with
  | xmm m => simp [decodeAvxRegW?, decodeXmm?_of_matches h]
  | ymm m => simp [decodeAvxRegW?, decodeYmm?_of_matches h]
  | zmm _ => exact False.elim h

private theorem decodeAvxRm?_of_matches [L : Labels] {memW : String} {aw : AvxWidth}
    {rm : AvxRegOrMem aw} {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (hno : noBareRelLabelAvxRm rm = true) (h : xedAvxRmMatches memW rm op pc sz L.label) :
    ∃ rm', decodeAvxRm? memW aw op = some rm' ∧ AvxRmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | avx r =>
    obtain ⟨nm, hreg, hm⟩ := h
    exact ⟨.avx r, by simp [decodeAvxRm?, hreg, decodeAvxRegW?_of_matches hm], rfl⟩
  | mem a =>
    obtain ⟨m, hmem, hw, hm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by simp [hmem])
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hno hm
    exact ⟨.mem a', by simp [decodeAvxRm?, hreg0, hw, hmem, ha'], hb, hi, d, hda, hd⟩

private theorem decodeAvxWidth_of_pair {L : Labels} {memW : String} {aw : AvxWidth}
    {d : AvxDst aw} {s : AvxRegOrMem aw} {o0 o1 : XedDecOp} {pc : Int64} {sz : Nat}
    (hc0 : (o0.vis != "SUPP") = true ∧ XedOpsClean [o0])
    (hnotmm : match d, s with | .mem _, .mem _ => False | _, _ => True)
    (hd : xedAvxRmMatches memW d o0 pc sz L.label)
    (hs : xedAvxRmMatches memW s o1 pc sz L.label) :
    decodeAvxPairWidth? o0 o1 = some aw := by
  unfold decodeAvxPairWidth?
  cases d with
  | avx r => obtain ⟨nm, hreg, hm0⟩ := hd; simp [hreg, decodeAvxRegAny?_of_matches hm0]
  | mem _ =>
    cases s with
    | mem _ => exact False.elim hnotmm
    | avx r =>
      have hreg0 : o0.reg? = none :=
        (hc0.2 o0 List.mem_cons_self hc0.1).1 (by rcases hd with ⟨m, hm, _⟩; simp [hm])
      obtain ⟨nm, hreg, hm1⟩ := hs; simp [hreg0, hreg, decodeAvxRegAny?_of_matches hm1]

private theorem decodeVexGprRm?_of_matches [L : Labels] {w : Width}
    {rm : RegOrMem w} {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (hno : noBareRelLabelRm rm = true) (h : xedVexGprRmMatches rm op pc sz L.label) :
    ∃ rm', decodeVexGprRm? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm ∧
      op.reg?.bind decodeXmm? = none := by
  cases rm with
  | reg r =>
    obtain ⟨nm, hreg, r64, rfl, rfl⟩ := h
    exact ⟨.reg (.low r64 w),
      by simp [decodeVexGprRm?, hreg, decodeRegW?, decodeRegAny?_regName], rfl,
      by simp [hreg, decodeXmm?_regName_none]⟩
  | mem a =>
    obtain ⟨m, hmem, hw, hm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by simp [hmem])
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hno hm
    exact ⟨.mem a', by simp [decodeVexGprRm?, hreg0, hw, hmem, ha'],
      ⟨hb, hi, d, hda, hd⟩, by simp [hreg0]⟩

private theorem avxRm_interp_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) (checkAlign : Bool := false)
    {ret₁ ret₂ : BitVec aw.bits → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @AvxRegOrMem.interp aw L₁ _ rm₁ s p ret₁ checkAlign =
    @AvxRegOrMem.interp aw L₂ _ rm₂ s p ret₂ checkAlign := by
  have hretEq : ret₁ = ret₂ := funext fun v => funext fun s' => hret v s'; subst hretEq
  cases rm₁ <;> cases rm₂ <;> first | (simp only [AvxRmAt] at h; subst h; rfl) | (cases h; done) |
    (rcases h with ⟨hb, hi, d, hd1, hd2⟩
     simp only [AvxRegOrMem.interp, AddrExpr.interp, hb, hi, hd1, ConstExpr.interp!, ← hd2])

private theorem setAvxLegacy_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) (v : BitVec aw.bits) (next : MachineData → Effects)
    (checkAlign : Bool := false) :
    @MachineData.setAvxLegacy aw L₁ _ s rm₁ v p next checkAlign =
    @MachineData.setAvxLegacy aw L₂ _ s rm₂ v p next checkAlign := by
  cases rm₁ <;> cases rm₂ <;> first | (simp only [AvxRmAt] at h; subst h; rfl) | (cases h; done) |
    (rcases h with ⟨hb, hi, d, hd1, hd2⟩
     simp only [MachineData.setAvxLegacy, AddrExpr.interp, hb, hi, hd1, ConstExpr.interp!, ← hd2])

private theorem setAvx_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) (v : BitVec aw.bits) (next : MachineData → Effects)
    (checkAlign : Bool := false) :
    @MachineData.setAvx aw L₁ _ s rm₁ v p next checkAlign =
    @MachineData.setAvx aw L₂ _ s rm₂ v p next checkAlign := by
  cases rm₁ <;> cases rm₂ <;> first | (simp only [AvxRmAt] at h; subst h; rfl) | (cases h; done) |
    (rcases h with ⟨hb, hi, d, hd1, hd2⟩
     simp only [MachineData.setAvx, AddrExpr.interp, hb, hi, hd1, ConstExpr.interp!, ← hd2])

private theorem evalConstInt_u8_eq (L : Labels) (p : Std.Rco Int64) {c : ConstExpr} {n : Int}
    (hev : evalConstInt c = .ok n) (hlo : 0 ≤ n) (hhi : n < 256) :
    (Int64.ofNat n.toNat : Int64) = @ConstExpr.interp! L c p := by
  rw [@evalConstInt_interp L p c n hev]; apply int64_eq_of_bv_eq
  rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

private theorem decodePrefixOk_of_xedMatches {x : XedDecodedInst} {ins : _root_.Instr}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hm : XedMatchesKraken x ins pc sz labels) : decodePrefixOk x = true := by
  rcases hm with ⟨_, ⟨hasz, hseg, hlock, hrep⟩, hbody⟩
  have hf3 : iclassUsesF3 x.iclass = xedUsesF3 ins := by
    cases ins with
    | avx az aw op =>
      cases az with
      | W8 | W16 | W32 => cases hbody
      | W64 =>
        cases op with
        | movups _ _ | movaps _ _ | movdqu _ _ | movdqa _ _ | addps _ _ | subps _ _
        | paddd _ _ | pshufb _ _ | sha256rnds2 _ _ | sha256msg1 _ _ | sha256msg2 _ _
        | pshufd _ _ _ | palignr _ _ _ | pblendw _ _ _ | vzeroupper =>
          cases aw with
          | W256 | W512 => cases hbody
          | W128 => rcases hbody with ⟨hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | vmovups _ _ | vmovdqu _ _ | vpaddd _ _ _ | vpsrld _ _ _ =>
          cases aw <;> (rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl)
        | vmovIn n dst _ =>
          cases aw with | W256 | W512 => cases hbody | W128 =>
          cases dst with | xmm _ =>
          rcases hbody with ⟨hn, hic, _⟩
          rcases hn with rfl | rfl <;> (dsimp only [xedUsesF3]; rw [hic]; rfl)
        | vmovOut n _ src =>
          cases aw with | W256 | W512 => cases hbody | W128 =>
          cases src with | xmm _ =>
          rcases hbody with ⟨hn, hic, _⟩
          rcases hn with rfl | rfl <;> (dsimp only [xedUsesF3]; rw [hic]; rfl)
        | vmovq dst src =>
          cases aw with | W256 | W512 => cases hbody | W128 =>
          cases dst with | xmm _ => cases src with | xmm _ =>
          rcases hbody with ⟨hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | _ => cases aw <;> cases hbody
    | regular az w op =>
      cases az with
      | W8 | W16 | W32 => cases hbody
      | W64 =>
        cases op with
        | add _ _ | or _ _ | adc _ _ | sbb _ _ | and _ _ | sub _ _ | xor _ _ | cmp _ _
        | mov _ _ | test _ _ =>
          rcases hbody with ⟨hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | not _ | neg _ | mul _ | imul1 _ | div _ | idiv _ | inc _ | dec _ =>
          rcases hbody with ⟨hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | rol _ _ | ror _ _ | shl _ _ | shr _ _ | sar _ _ =>
          rcases hbody with ⟨hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | shld _ _ _ | shrd _ _ _ | shlx _ _ _ | sarx _ _ _ | shrx _ _ _
        | popcnt _ _ | tzcnt _ _ | lzcnt _ _ | adcx _ _ | adox _ _
        | movzx _ _ | lea _ _ | bswap _ | rorx _ _ _ | mulx _ _ _ =>
          rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | movsx _ _ =>
          rcases hbody with ⟨_, hic, _⟩
          dsimp only [xedUsesF3]; split at hic <;> (rw [hic]; rfl)
        | setcc cc _ =>
          rcases hbody with ⟨_, hic, _⟩
          dsimp only [xedUsesF3]; cases cc <;> (dsimp only [condIclass] at hic; rw [hic]; rfl)
        | cmovcc cc _ _ =>
          rcases hbody with ⟨_, hic, _⟩
          dsimp only [xedUsesF3]; cases cc <;> (dsimp only [condIclass] at hic; rw [hic]; rfl)
        | jcc cc _ =>
          rcases hbody with ⟨_, hic, _⟩
          dsimp only [xedUsesF3]; cases cc <;> (dsimp only [condIclass] at hic; rw [hic]; rfl)
        | imul dst s1 _ =>
          cases dst with | some _ => cases hbody | none =>
          cases s1 with | mem _ => cases hbody | reg _ =>
          rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | jmp tgt | call tgt =>
          cases tgt <;> (rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl)
        | push src =>
          cases src with | imm _ => cases hbody | regOrMem rm =>
          cases rm with | mem _ => cases hbody | reg _ =>
          rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | pop d =>
          cases d with | mem _ => cases hbody | reg _ =>
          rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | ret => rcases hbody with ⟨_, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | prefetch hint _ =>
          rcases hbody with ⟨_, hic, _⟩
          dsimp only [xedUsesF3]; cases hint <;> (rw [hic]; rfl)
        | nop _ =>
          rcases hbody with ⟨_, _, _, _, hic, _⟩; dsimp only [xedUsesF3]; rw [hic]; rfl
        | movs _ | stos _ | cld | std | rcr _ _ | rcl _ _ | nopalign _ _ => cases hbody
  simp [decodePrefixOk, hasz, hseg, hlock, hrep, hf3]

private theorem decSetcc (L : Labels) {x : XedDecodedInst} {pc : Int64} (cc : CondCode)
    {d : Dst .W8} (hc : XedOpsClean x.ops) (hic : x.iclass = "SET" ++ condIclass cc)
    (hosz : x.env.get "OSZ" = 0) {o0 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    (hno : noBareRelLabelRm d = true)
    (hd : xedRmMatches d o0 x.env pc x.len L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 .W8 (.setcc cc d)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := decodeAnyRmW?_of_matches hc0.1 hc0.2 hno hd
  refine ⟨{ len := x.len, instr := .regular .W64 .W8 (.setcc cc d') }, ?_, rfl,
    fun _ _ _ => instr_regular_congr _ L (by
      dsimp only [Operation.interp]
      exact @rm_set_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hda _ _ _ _ (fun _ => rfl))⟩
  cases cc <;> (
    dsimp only [condIclass] at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz]
    simp only [bind, Option.bind, hd']; rfl)

private theorem decJcc (L : Labels) {x : XedDecodedInst} {pc : Int64} (cc : CondCode)
    (l : Kraken.Label) (hic : x.iclass = "J" ++ condIclass cc)
    (hosz : x.env.get "OSZ" = 0) (hp66 : x.env.get "PREFIX66" = 0) (heosz : x.env.get "EOSZ" = 3)
    {o0 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0])
    {disp : Nat} (himm : o0.imm? = some disp)
    (hrel : pc + Int64.ofNat x.len +
      Int64.ofBitVec ((BitVec.ofNat (x.env.get "DISP_WIDTH") disp).signExtend 64) = L.label l) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.regular .W64 .W64 (.jcc cc l)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  let rel := Int64.ofBitVec ((BitVec.ofNat (x.env.get "DISP_WIDTH") disp).signExtend 64)
  refine ⟨{ len := x.len, instr := .regular .W64 .W64 (.jcc cc ""), jccRel? := some rel },
    ?_, rfl, fun _ _ _ => instr_regular_congr _ L (by
      dsimp only [Operation.interp, Labels.label!, Labels.label?, decLabels, Option.map_some]
      change _ = L.label! l at hrel
      rw [hrel]; rfl)⟩
  cases cc <;> (
    dsimp only [condIclass] at hic; dsimp only [decodeToKrakenBody]
    rw [hic, hops, hosz, hp66, heosz]; simp only [bind, Option.bind, himm]; rfl)

private theorem decodeToKrakenBody_avx {x : XedDecodedInst}
    (h : x.iclass ∈ ["MOVAPS", "MOVDQU", "MOVDQA", "PADDD", "PSHUFB", "SHA256RNDS2",
      "SHA256MSG1", "SHA256MSG2", "PSHUFD", "PALIGNR", "PBLENDW", "VMOVUPS", "VMOVDQU",
      "VMOVD", "VMOVQ", "VZEROUPPER", "VPADDD", "VPSRLD"]) :
    decodeToKrakenBody x = decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
      (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    (dsimp only [decodeToKrakenBody]; rw [h]; rfl)

private inductive AvxMovTag | movups | movaps | movdqu | movdqa
private def AvxMovTag.toOp : AvxMovTag → AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128
  | .movups => .movups | .movaps => .movaps | .movdqu => .movdqu | .movdqa => .movdqa
private def AvxMovTag.memW : AvxMovTag → String
  | .movups | .movaps => "ps" | .movdqu | .movdqa => "dq"
private def AvxMovTag.ic : AvxMovTag → String
  | .movups => "MOVUPS" | .movaps => "MOVAPS" | .movdqu => "MOVDQU" | .movdqa => "MOVDQA"

private theorem decAvxMov128 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxMovTag)
    {d : AvxDst .W128} {s : AvxRegOrMem .W128} (hc : XedOpsClean x.ops) (hic : x.iclass = t.ic)
    (hosz : x.env.get "OSZ" = 0) (hp66 : t = .movdqa → x.env.get "PREFIX66" = 1)
    (hno : noBareRelLabelAvxRm d = true ∧ noBareRelLabelAvxRm s = true) {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hd : xedAvxRmMatches t.memW d o0 pc x.len L.label)
    (hs : xedAvxRmMatches t.memW s o1 pc x.len L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp d s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ :=
    @decodeAvxRm?_of_matches L t.memW .W128 d o0 pc x.len hc0.1 hc0.2 hno.1 hd
  obtain ⟨s', hs', hsa⟩ :=
    @decodeAvxRm?_of_matches L t.memW .W128 s o1 pc x.len hc1.1 hc1.2 hno.2 hs
  refine ⟨{ len := x.len, instr := .avx .W64 .W128 (t.toOp d' s') }, ?_, rfl, fun st next _ => ?_⟩
  · cases t with
    | movups =>
      dsimp only [AvxMovTag.ic, AvxMovTag.memW] at hic hd' hs'
      dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz]
      simp [decodeAvx128Rm?, bind, Option.bind, hd', hs']; rfl
    | movaps | movdqu =>
      rw [decodeToKrakenBody_avx (by simp [hic, AvxMovTag.ic])]; dsimp only [decodeAvxBody]
      rw [hic, hops, hosz]; simp [AvxMovTag.ic, AvxMovTag.memW] at hd' hs' ⊢; simp [hd', hs']; rfl
    | movdqa =>
      have h6 := hp66 rfl
      rw [decodeToKrakenBody_avx (by simp [hic, AvxMovTag.ic])]; dsimp only [decodeAvxBody]
      rw [hic, hops, hosz, h6]
      simp [AvxMovTag.ic, AvxMovTag.memW] at hd' hs' ⊢; simp [hd', hs']; rfl
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxMovTag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st _ _ _ (fun v st' =>
          @setAvxLegacy_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next _))

private inductive AvxBinTag | paddd | pshufb | sha256rnds2 | sha256msg1 | sha256msg2
private def AvxBinTag.toOp : AvxBinTag → AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128
  | .paddd => .paddd | .pshufb => .pshufb | .sha256rnds2 => .sha256rnds2
  | .sha256msg1 => .sha256msg1 | .sha256msg2 => .sha256msg2
private def AvxBinTag.ic : AvxBinTag → String
  | .paddd => "PADDD" | .pshufb => "PSHUFB" | .sha256rnds2 => "SHA256RNDS2"
  | .sha256msg1 => "SHA256MSG1" | .sha256msg2 => "SHA256MSG2"

private theorem decAvxBin128 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxBinTag)
    {m : RegMm} {s : AvxRegOrMem .W128} (hc : XedOpsClean x.ops) (hic : x.iclass = t.ic)
    (hosz : x.env.get "OSZ" = 0) (hp66 : t = .paddd ∨ t = .pshufb → x.env.get "PREFIX66" = 1)
    (hno : noBareRelLabelAvxRm s = true) {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches m nm)
    (hs : xedAvxRmMatches "dq" s o1 pc x.len L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp (.avx (.xmm m)) s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, hm0⟩ := hm0
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L "dq" .W128 s o1 pc x.len hc1.1 hc1.2 hno hs
  refine ⟨{ len := x.len, instr := .avx .W64 .W128 (t.toOp (.avx (.xmm m)) s') }, ?_, rfl,
    fun st next _ => ?_⟩
  · cases t with
    | paddd | pshufb =>
      have h6 := hp66 (by simp); rw [decodeToKrakenBody_avx (by simp [hic, AvxBinTag.ic])]
      dsimp only [decodeAvxBody]; rw [hic, hops, hosz, h6]
      simp [AvxBinTag.ic, bind, Option.bind, hr0, decodeXmm?_of_matches hm0, hs']; rfl
    | sha256rnds2 | sha256msg1 | sha256msg2 =>
      rw [decodeToKrakenBody_avx (by simp [hic, AvxBinTag.ic])]
      dsimp only [decodeAvxBody]; rw [hic, hops, hosz]
      simp [AvxBinTag.ic, bind, Option.bind, hr0, decodeXmm?_of_matches hm0, hs']; rfl
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxBinTag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st true _ _ (fun _ _ => rfl))

private inductive AvxImmTag | pshufd | palignr | pblendw
private def AvxImmTag.toOp : AvxImmTag → AvxDst .W128 → AvxRegOrMem .W128 → ConstExpr →
    AvxOperation .W128
  | .pshufd => .pshufd | .palignr => .palignr | .pblendw => .pblendw
private def AvxImmTag.ic : AvxImmTag → String
  | .pshufd => "PSHUFD" | .palignr => "PALIGNR" | .pblendw => "PBLENDW"

private theorem decAvxImm128 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxImmTag)
    {m : RegMm} {s : AvxRegOrMem .W128} {imm : ConstExpr} (hc : XedOpsClean x.ops)
    (hic : x.iclass = t.ic) (hosz : x.env.get "OSZ" = 0) (hp66 : x.env.get "PREFIX66" = 1)
    (hno : noBareRelLabelAvxRm s = true) {o0 o1 o2 : XedDecOp} {n : Int}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches m nm)
    (hs : xedAvxRmMatches "dq" s o1 pc x.len L.label)
    (hev : evalConstInt imm = .ok n) (hlo : 0 ≤ n) (hhi : n < 256)
    (himm : o2.imm? = some n.toNat) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp (.avx (.xmm m)) s imm)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, hm0⟩ := hm0
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L "dq" .W128 s o1 pc x.len hc1.1 hc1.2 hno hs
  have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
  refine ⟨{ len := x.len,
            instr := .avx .W64 .W128 (t.toOp (.avx (.xmm m)) s' (.int64 (Int64.ofNat n.toNat))) },
    ?_, rfl, fun st next _ => ?_⟩
  · cases t <;> (
      rw [decodeToKrakenBody_avx (by simp [hic, AvxImmTag.ic])]
      dsimp only [decodeAvxBody]; rw [hic, hops, hosz, hp66]
      simp [AvxImmTag.ic, bind, Option.bind, hr0, decodeXmm?_of_matches hm0, hs', himm]; rfl)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxImmTag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st true _ _ (fun _ _ => by simp only [ConstExpr.interp!]; rw [hceq]; rfl))

private theorem decVmovPair (L : Labels) {x : XedDecodedInst} {pc : Int64} (isUps : Bool)
    {aw : AvxWidth} {d : AvxDst aw} {s : AvxRegOrMem aw} (hc : XedOpsClean x.ops)
    (hic : x.iclass = if isUps then "VMOVUPS" else "VMOVDQU") (hosz : x.env.get "OSZ" = 0)
    (hnotmm : match d, s with | .mem _, .mem _ => False | _, _ => True)
    (hno : noBareRelLabelAvxRm d = true ∧ noBareRelLabelAvxRm s = true)
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hd : xedAvxRmMatches (if aw == .W256 then "qq" else "dq") d o0 pc x.len L.label)
    (hs : xedAvxRmMatches (if aw == .W256 then "qq" else "dq") s o1 pc x.len L.label) :
    let mk {w : AvxWidth} (a : AvxDst w) (b : AvxRegOrMem w) : AvxOperation w :=
      if isUps then .vmovups a b else .vmovdqu a b
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 aw (mk d s)) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  intro mk
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := @decodeAvxRm?_of_matches L _ aw d o0 pc x.len hc0.1 hc0.2 hno.1 hd
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L _ aw s o1 pc x.len hc1.1 hc1.2 hno.2 hs
  have hawDet := decodeAvxWidth_of_pair (L := L) hc0 hnotmm hd hs
  refine ⟨{ len := x.len, instr := .avx .W64 aw (mk d' s') }, ?_, rfl, fun st next _ => ?_⟩
  · cases isUps <;> (
      rw [decodeToKrakenBody_avx (by simp [hic])]
      dsimp only [decodeAvxBody]; rw [hic, hops, hosz]
      simp only [beq_self_eq_true, ↓reduceIte, bind, Option.bind, hawDet, hd', hs']; rfl)
  · cases isUps <;> (
      dsimp only [Instr.interp, AvxOperation.interp, mk]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st false _ _ (fun v st' =>
          @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next false))

private theorem decodeAvx_of_xedMatches (L : Labels) {x : XedDecodedInst} {az : Width}
    {aw : AvxWidth} {op : AvxOperation aw} {pc : Int64} (hc : XedOpsClean x.ops)
    (hno : noBareRelLabelInstr (.avx az aw op) = true)
    (hm : XedMatchesKraken x (.avx az aw op) pc x.len L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx az aw op) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  rcases hm with ⟨_, _, hm⟩
  cases az with
  | W8 | W16 | W32 => cases hm
  | W64 =>
    cases op with
    | addps _ _ | subps _ _ => dsimp only [noBareRelLabelInstr] at hno; cases hno
    | movups d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      let ⟨hic, hosz, _, _, _, hops, hd, hs⟩ := hm
      exact decAvxMov128 L .movups hc hic hosz nofun (by simpa [noBareRelLabelInstr] using hno)
        hops (by cases d with | avx r => cases r; exact hd | mem _ => exact hd)
        (by cases s with | avx r => cases r; exact hs | mem _ => exact hs)
    | movaps d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      let ⟨hic, hosz, _, _, _, hops, hd, hs⟩ := hm
      exact decAvxMov128 L .movaps hc hic hosz nofun (by simpa [noBareRelLabelInstr] using hno)
        hops (by cases d with | avx r => cases r; exact hd | mem _ => exact hd)
        (by cases s with | avx r => cases r; exact hs | mem _ => exact hs)
    | movdqu d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      let ⟨hic, hosz, _, _, _, hops, hd, hs⟩ := hm
      exact decAvxMov128 L .movdqu hc hic hosz nofun (by simpa [noBareRelLabelInstr] using hno)
        hops hd hs
    | movdqa d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      let ⟨hic, hosz, hp66, _, _, _, hops, hd, hs⟩ := hm
      exact decAvxMov128 L .movdqa hc hic hosz (fun _ => hp66)
        (by simpa [noBareRelLabelInstr] using hno) hops hd hs
    | paddd d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, hp66, _, _, hops, hm0, hs⟩ := hm
      exact decAvxBin128 L .paddd hc hic hosz (fun _ => hp66)
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs
    | pshufb d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, hp66, _, _, hops, hm0, hs⟩ := hm
      exact decAvxBin128 L .pshufb hc hic hosz (fun _ => hp66)
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs
    | sha256rnds2 d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, _, _, hops, hm0, hs⟩ := hm
      exact decAvxBin128 L .sha256rnds2 hc hic hosz (by rintro (h | h) <;> cases h)
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs
    | sha256msg1 d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, _, _, hops, hm0, hs⟩ := hm
      exact decAvxBin128 L .sha256msg1 hc hic hosz (by rintro (h | h) <;> cases h)
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs
    | sha256msg2 d s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, _, _, hops, hm0, hs⟩ := hm
      exact decAvxBin128 L .sha256msg2 hc hic hosz (by rintro (h | h) <;> cases h)
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs
    | pshufd d s imm =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, hp66, _, _, _, _, hops, hm0, hs, hev, hlo, hhi, himm⟩ := hm
      exact decAvxImm128 L .pshufd hc hic hosz hp66
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs hev hlo hhi himm
    | palignr d s imm =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, hp66, _, _, _, _, hops, hm0, hs, hev, hlo, hhi, himm⟩ := hm
      exact decAvxImm128 L .palignr hc hic hosz hp66
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs hev hlo hhi himm
    | pblendw d s imm =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd => cases rd with | xmm m =>
      let ⟨hic, hosz, hp66, _, _, _, _, hops, hm0, hs, hev, hlo, hhi, himm⟩ := hm
      exact decAvxImm128 L .pblendw hc hic hosz hp66
        (by simpa [noBareRelLabelInstr, noBareRelLabelAvxRm] using hno) hops hm0 hs hev hlo hhi himm
    | vmovups d s =>
      cases aw with
      | W512 => rcases hm with ⟨haw, _⟩; rcases haw with h | h <;> cases h
      | W128 | W256 =>
        let ⟨_, hic, hosz, hnotmm, _, _, hops, hd, hs⟩ := hm
        exact decVmovPair L true hc hic hosz hnotmm (by simpa [noBareRelLabelInstr] using hno)
          hops hd hs
    | vmovdqu d s =>
      cases aw with
      | W512 => rcases hm with ⟨haw, _⟩; rcases haw with h | h <;> cases h
      | W128 | W256 =>
        let ⟨_, hic, hosz, hnotmm, _, _, hops, hd, hs⟩ := hm
        exact decVmovPair L false hc hic hosz hnotmm (by simpa [noBareRelLabelInstr] using hno)
          hops hd hs
    | vmovIn n dst s =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases dst with | xmm rd =>
      rcases hm with ⟨hn, hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, hs⟩
      have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨s', hs', hsa, hnotXmm⟩ :=
        @decodeVexGprRm?_of_matches L n s o1 pc x.len hc1.1 hc1.2 hno hs
      have ho0 : o0.reg?.bind decodeXmm? = some rd := by rw [hr0]; exact decodeXmm?_of_matches hm0
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vmovIn n (.xmm rd) s') }, ?_, rfl,
        fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ n ⟨pc, pc + Int64.ofNat x.len⟩
            s' s hsa st _ _ (fun _ _ => rfl)⟩
      rcases hn with rfl | rfl
      · have hic' : x.iclass = "VMOVD" := hic; rw [decodeToKrakenBody_avx (by simp [hic'])]
        dsimp only [decodeAvxBody]; rw [hic', hops, hosz]; dsimp only; rw [ho0]
        simp only [bind, Option.bind, beq_self_eq_true, ↓reduceIte, hs']; rfl
      · have hic' : x.iclass = "VMOVQ" := hic; rw [decodeToKrakenBody_avx (by simp [hic'])]
        dsimp only [decodeAvxBody]; rw [hic', hops, hosz]; dsimp only; rw [ho0, hnotXmm]
        simp only [bind, Option.bind, beq_self_eq_true, ↓reduceIte, hs']; rfl
    | vmovOut n d src =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases src with | xmm rs =>
      rcases hm with ⟨hn, hic, hosz, o0, o1, hops, hd, ⟨nm1, hr1, hm1⟩⟩
      have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
      obtain ⟨d', hd', hda, hnotXmm⟩ :=
        @decodeVexGprRm?_of_matches L n d o0 pc x.len hc0.1 hc0.2 hno hd
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vmovOut n d' (.xmm rs)) }, ?_, rfl,
        fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @rm_set_congr (decLabels _ pc) L ⟨.W64⟩ n ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st _ _ _ (fun _ => rfl)⟩
      rcases hn with rfl | rfl
      · have hic' : x.iclass = "VMOVD" := hic; rw [decodeToKrakenBody_avx (by simp [hic'])]
        dsimp only [decodeAvxBody]; rw [hic', hops, hosz]; dsimp only; rw [hnotXmm]
        simp only [bind, Option.bind, beq_self_eq_true, ↓reduceIte, hd', hr1,
          decodeXmm?_of_matches hm1]; rfl
      · have hic' : x.iclass = "VMOVQ" := hic; rw [decodeToKrakenBody_avx (by simp [hic'])]
        dsimp only [decodeAvxBody]; rw [hic', hops, hosz]; dsimp only; rw [hnotXmm]
        simp only [bind, Option.bind, beq_self_eq_true, ↓reduceIte, hd', hr1,
          decodeXmm?_of_matches hm1]; rfl
    | vmovq dst src =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      cases dst with | xmm rd => cases src with | xmm rs =>
      rcases hm with ⟨hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩⟩
      have ho0 : o0.reg?.bind decodeXmm? = some rd := by rw [hr0]; exact decodeXmm?_of_matches hm0
      have ho1 : o1.reg?.bind decodeXmm? = some rs := by rw [hr1]; exact decodeXmm?_of_matches hm1
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs)) }, ?_, rfl,
        fun _ _ _ => rfl⟩
      rw [decodeToKrakenBody_avx (by simp [hic])]
      dsimp only [decodeAvxBody]; rw [hic, hops, hosz]; dsimp only; rw [ho0, ho1]; rfl
    | vzeroupper =>
      cases aw with | W256 | W512 => cases hm | W128 =>
      rcases hm with ⟨hic, hosz, hops⟩
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 .vzeroupper }, ?_, rfl, fun _ _ _ => rfl⟩
      rw [decodeToKrakenBody_avx (by simp [hic])]
      dsimp only [decodeAvxBody]; rw [hic, hops, hosz]; rfl
    | vpaddd d s1 s2 =>
      cases aw with
      | W512 => rcases hm with ⟨haw, _⟩; rcases haw with h | h <;> cases h
      | W128 | W256 =>
        cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd =>
        cases s1 with | mem _ => exact False.elim hm.2.2.2 | avx r1 =>
        rcases hm with ⟨_, hic, hosz, o0, o1, o2, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2⟩
        dsimp only [noBareRelLabelInstr] at hno; simp only [Bool.and_eq_true] at hno
        have hc2 := op_clean_of_filter hc
          (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨s2', hs2', hsa2⟩ :=
          @decodeAvxRm?_of_matches L _ _ s2 o2 pc x.len hc2.1 hc2.2 hno.2 hs2
        refine ⟨{ len := x.len, instr := .avx .W64 _ (.vpaddd (.avx rd) (.avx r1) s2') },
          ?_, rfl, fun st next _ => by
            dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
            exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ ⟨pc, pc + Int64.ofNat x.len⟩
              s2' s2 hsa2 st false _ _ (fun _ _ => rfl)⟩
        rw [decodeToKrakenBody_avx (by simp [hic])]
        dsimp only [decodeAvxBody]; rw [hic, hops, hosz]
        simp [bind, Option.bind, hr0, decodeAvxRegAny?_of_matches hm0,
          hr1, decodeAvxRegW?_of_matches hm1, hs2']; rfl
    | vpsrld d s imm =>
      cases aw with
      | W512 => rcases hm with ⟨haw, _⟩; rcases haw with h | h <;> cases h
      | W128 | W256 =>
        cases d with | mem _ => exact False.elim hm.2.2.2 | avx rd =>
        cases s with | mem _ => exact False.elim hm.2.2.2 | avx rs =>
        rcases hm with ⟨_, hic, hosz, o0, o1, o2, n, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩,
          hev, hlo, hhi, himm⟩
        have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
        refine ⟨{ len := x.len,
                  instr := .avx .W64 _ (.vpsrld (.avx rd) (.avx rs)
                    (.int64 (Int64.ofNat n.toNat))) }, ?_, rfl, fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp, AvxRegOrMem.interp]
          congr 1; funext _; simp only [ConstExpr.interp!]; rw [hceq]; rfl⟩
        rw [decodeToKrakenBody_avx (by simp [hic])]
        dsimp only [decodeAvxBody]; rw [hic, hops, hosz]
        simp [bind, Option.bind, hr0, decodeAvxRegAny?_of_matches hm0,
          hr1, decodeAvxRegW?_of_matches hm1, himm]; rfl
    | _ => cases aw <;> cases hm

private theorem decodeToKrakenBody_of_xedMatches (L : Labels) {x : XedDecodedInst}
    {ins : _root_.Instr} {pc : Int64} {sz : Nat} (hc : XedOpsClean x.ops)
    (hno : noBareRelLabelInstr ins = true) (hm : XedMatchesKraken x ins pc sz L.label) :
    ∃ dec : DecodedX64Step, decodeToKrakenBody x = some dec ∧ dec.len = sz ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat sz⟩ next jmp =
        @Instr.interp L ins st ⟨pc, pc + Int64.ofNat sz⟩ next jmp := by
  have hmOrig := hm
  rcases hm with ⟨hlen, _, hm⟩; subst hlen
  cases ins with
  | avx az aw op => exact decodeAvx_of_xedMatches L hc hno hmOrig
  | regular az w op =>
    cases az with
    | W16 | W32 | W8 => cases hm
    | W64 =>
      let p : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat x.len⟩
      cases op with
      | add d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .add hic hno hops hd hs
      | or d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .or hic hno hops hd hs
      | adc d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .adc hic hno hops hd hs
      | sbb d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .sbb hic hno hops hd hs
      | and d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .and hic hno hops hd hs
      | sub d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .sub hic hno hops hd hs
      | xor d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .xor hic hno hops hd hs
      | cmp d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .cmp hic hno hops hd hs
      | mov d s => let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .mov hic hno hops hd hs
      | test d s =>
        let ⟨hic, _, _, _, hops, hd, hs⟩ := hm; exact decBin L hc .test hic hno hops hd hs
      | not d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .not hic hno hops hd
      | neg d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .neg hic hno hops hd
      | mul d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .mul hic hno hops hd
      | imul1 d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .imul1 hic hno hops hd
      | div d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .div hic hno hops hd
      | idiv d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .idiv hic hno hops hd
      | inc d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .inc hic hno hops hd
      | dec d => let ⟨hic, _, _, hops, hd⟩ := hm; exact decUn L hc .dec hic hno hops hd
      | rol d c => let ⟨hic, _, _, _, hops, hd, hl⟩ := hm; exact decSh L hc .rol hic hno hops hd hl
      | ror d c => let ⟨hic, _, _, _, hops, hd, hl⟩ := hm; exact decSh L hc .ror hic hno hops hd hl
      | shl d c => let ⟨hic, _, _, _, hops, hd, hl⟩ := hm; exact decSh L hc .shl hic hno hops hd hl
      | shr d c => let ⟨hic, _, _, _, hops, hd, hl⟩ := hm; exact decSh L hc .shr hic hno hops hd hl
      | sar d c => let ⟨hic, _, _, _, hops, hd, hl⟩ := hm; exact decSh L hc .sar hic hno hops hd hl
      | shld d s c => let ⟨_, hic, _, _, _, _, hops, hd, m1, hl⟩ := hm
                      exact decShd L hc .shld hic hno hops hd m1 hl
      | shrd d s c => let ⟨_, hic, _, _, _, _, hops, hd, m1, hl⟩ := hm
                      exact decShd L hc .shrd hic hno hops hd m1 hl
      | shlx d s1 s2 => let ⟨_, hic, hosz, _, _, _, hops, m0, s1, m2⟩ := hm
                        exact decShx L hc .shlx hic hosz hno hops m0 s1 m2
      | sarx d s1 s2 => let ⟨_, hic, hosz, _, _, _, hops, m0, s1, m2⟩ := hm
                        exact decShx L hc .sarx hic hosz hno hops m0 s1 m2
      | shrx d s1 s2 => let ⟨_, hic, hosz, _, _, _, hops, m0, s1, m2⟩ := hm
                        exact decShx L hc .shrx hic hosz hno hops m0 s1 m2
      | popcnt d s =>
        let ⟨_, hic, _, _, _, hops, m0, hs⟩ := hm
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .popcnt hic trivial hops m0 (decodeAnyRmW?_of_matches hc1.1 hc1.2 hno hs)
      | tzcnt d s =>
        let ⟨_, hic, _, _, _, hops, m0, hs⟩ := hm
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .tzcnt hic trivial hops m0 (decodeAnyRmW?_of_matches hc1.1 hc1.2 hno hs)
      | lzcnt d s =>
        let ⟨_, hic, _, _, _, hops, m0, hs⟩ := hm
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .lzcnt hic trivial hops m0 (decodeAnyRmW?_of_matches hc1.1 hc1.2 hno hs)
      | adcx d s =>
        let ⟨_, hic, hosz, hp66, _, _, hops, m0, hs⟩ := hm
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .adcx hic ⟨hosz, hp66⟩ hops m0
          (decodeFixedRmW?_of_matches hc1.1 hc1.2 hno hs)
      | adox d s =>
        let ⟨_, hic, hosz, hp66, _, _, hops, m0, hs⟩ := hm
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L .adox hic ⟨hosz, hp66⟩ hops m0
          (decodeFixedRmW?_of_matches hc1.1 hc1.2 hno hs)
      | cmovcc cc d s =>
        let ⟨_, hic, _, _, _, hops, m0, hs⟩ := hm
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact decRegRm L (.cmovcc cc) hic trivial hops m0
          (decodeAnyRmW?_of_matches hc1.1 hc1.2 hno hs)
      | movsx d s =>
        let ⟨_, hic, _, _, _, hops, hd, hdr, hs⟩ := hm
        cases d with | mem _ => exact False.elim hdr | reg _ =>
        exact decExt L false hc hic
          (by dsimp only [noBareRelLabelInstr, noBareRelLabelOp] at hno
              exact (Bool.and_eq_true _ _ |>.mp hno).2) hops hd hs
      | movzx d s =>
        let ⟨_, hic, _, _, _, hops, hd, hdr, hs⟩ := hm
        cases d with | mem _ => exact False.elim hdr | reg _ =>
        exact decExt L true hc hic
          (by dsimp only [noBareRelLabelInstr, noBareRelLabelOp] at hno
              exact (Bool.and_eq_true _ _ |>.mp hno).2) hops hd hs
      | setcc cc d =>
        rcases hm with ⟨rfl, hic, hosz, o0, hops, hd⟩
        exact decSetcc L cc hc hic hosz hops hno hd
      | lea d a =>
        rcases hm with ⟨_, hic, _, o0, o1, hops, ⟨nm0, hr0, r0, rfl, rfl⟩, ⟨m, hm, hmem⟩⟩
        obtain ⟨a', da, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hno hmem
        refine ⟨{ len := x.len, instr := .regular .W64 w (.lea (.low r0 w) a') }, ?_, rfl,
          fun _ _ _ => instr_regular_congr _ L (by
            dsimp only [Operation.interp, AddrExpr.interp]
            simp only [hb, hi, hda, ConstExpr.interp!, ← hd])⟩
        dsimp only [decodeToKrakenBody]; rw [hic, hops]
        simp [bind, Option.bind, hr0, decodeRegAny?_regName, hm, ha']; rfl
      | imul dst src1 src2 => cases dst with | some _ => cases hm | none => cases src1 with
        | mem _ => cases hm
        | reg d => rcases hm with ⟨_, hic, _, hm⟩; cases src2 with
          | regOrMem rm =>
            rcases hm with ⟨o0, o1, hops, ⟨nm0, hr0, r0, rfl, rfl⟩, hrm⟩
            have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨rm', hrm', hrma⟩ := decodeAnyRmW?_of_matches hc1.1 hc1.2
              (by dsimp only [noBareRelLabelInstr, noBareRelLabelOp] at hno
                  exact (Bool.and_eq_true _ _ |>.mp hno).2) hrm
            exact decImul2 L r0 (Or.inl rfl) (s' := .regOrMem rm') hrma (by
              dsimp only [decodeToKrakenBody]; rw [hic, hops]
              simp [bind, Option.bind, hr0, decodeRegAny?_regName, hrm']; rfl)
          | imm c =>
            rcases hm with ⟨o0, o1, o2, iv, hops, ⟨nm0, hr0, r0, rfl, rfl⟩,
              ⟨nm1, hr1, hm1⟩, himm, hm⟩
            obtain ⟨i, hi, hbv⟩ := decodeImmInt64?_of_matches p hm
            exact decImul2 L r0 (Or.inr rfl) (s' := .imm (.int64 i)) ⟨i, rfl, hbv⟩ (by
              dsimp only [decodeToKrakenBody]; rw [hic, hops]
              simp [bind, Option.bind, hr0, decodeRegAny?_regName, decodeRmW?, hr1,
                decodeRegW?_of_matches hm1, himm, hi]; rfl)
      | bswap d =>
        rcases hm with ⟨hw, hic, hosz, o0, hops, ⟨nm0, hr0, r0, rfl, rfl⟩⟩
        refine ⟨{ len := x.len, instr := .regular .W64 w (.bswap (.low r0 w)) },
          ?_, rfl, fun _ _ _ => rfl⟩
        rcases hw with rfl | rfl <;> (
          dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz]
          simp [bind, Option.bind, hr0, decodeRegAny?_regName]
          first | rfl | decide)
      | rorx d s c =>
        rcases hm with ⟨_, hic, hosz, o0, o1, o2, n, hops, ⟨nm0, hr0, r0, rfl, rfl⟩,
          hs, hev, _, _, himm⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨s', hs', hsa⟩ := decodeFixedRmW?_of_matches hc1.1 hc1.2 hno hs
        have hceq : (Int64.ofNat n.toNat : Int64) = @ConstExpr.interp! L c p := by
          rw [@evalConstInt_interp L p c n hev]; apply int64_eq_of_bv_eq
          rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofBitVec]
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega
        let ins : _root_.Instr := .regular .W64 w
          (.rorx (.low r0 w) s' (.int64 (Int64.ofNat n.toNat)))
        refine ⟨{ len := x.len, instr := ins }, ?_, rfl, fun st _ _ => instr_regular_congr _ L (by
          dsimp only [Operation.interp]
          cases w <;> dsimp only <;> first
            | rfl
            | (apply @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa
               intro _ _; simp only [ConstExpr.interp!]; rw [hceq]))⟩
        dsimp only [ins, decodeToKrakenBody]; rw [hic, hops, hosz]
        simp [bind, Option.bind, hr0, decodeRegAny?_regName, hs', himm]; rfl
      | mulx hi lo s =>
        rcases hm with ⟨_, hic, hosz, o0, o1, o2, hops, ⟨nm0, hr0, r0, rfl, rfl⟩,
          ⟨nm1, hr1, hm1⟩, hs⟩
        have hc2 := op_clean_of_filter hc
          (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨s', hs', hsa⟩ := decodeFixedRmW?_of_matches hc2.1 hc2.2 hno hs
        refine ⟨{ len := x.len, instr := .regular .W64 w (.mulx (.low r0 w) lo s') }, ?_, rfl,
          fun st _ _ => instr_regular_congr _ L (by
            dsimp only [Operation.interp]
            exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ _ _ _ hsa st _ _ (fun _ _ => rfl))⟩
        dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz]
        simp [bind, Option.bind, hr0, decodeRegAny?_regName, hr1,
          decodeRegW?_of_matches hm1, hs']
        rfl
      | jcc cc l =>
        rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, hops, hlhs, _, disp, himm, hrel⟩
        dsimp only [extractRelLabel?] at hrel
        exact decJcc L cc l hic hosz hp66 heosz hops himm hrel
      | jmp tgt => cases tgt with
        | rel c => rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, hops, hrel⟩
                   exact decJmp L false (.rel c) hic hosz hp66 heosz hc hno ⟨o0, hops, hrel⟩
        | reg r => rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, nm, hops, hr0, hm0⟩
                   exact decJmp L false (.reg r) hic hosz hp66 heosz hc trivial
                     ⟨o0, nm, hops, hr0, hm0⟩
        | mem a => rcases hm with ⟨rfl, hic, hosz, hp66, o0, m, hops, hmem, hm', _, heosz⟩
                   exact decJmp L false (.mem a) hic hosz hp66 heosz hc hno ⟨o0, m, hops, hmem, hm'⟩
      | call tgt => cases tgt with
        | rel c => rcases hm with ⟨rfl, hic, _, hosz, hp66, heosz, o0, hops, hrel⟩
                   exact decJmp L true (.rel c) hic hosz hp66 heosz hc hno ⟨o0, hops, hrel⟩
        | reg r => rcases hm with ⟨rfl, hic, hosz, hp66, heosz, o0, nm, hops, hr0, hm0⟩
                   exact decJmp L true (.reg r) hic hosz hp66 heosz hc trivial
                     ⟨o0, nm, hops, hr0, hm0⟩
        | mem a => rcases hm with ⟨rfl, hic, hosz, hp66, o0, m, hops, hmem, hm', _, heosz⟩
                   exact decJmp L true (.mem a) hic hosz hp66 heosz hc hno ⟨o0, m, hops, hmem, hm'⟩
      | push src => cases src with | imm _ => cases hm | regOrMem rm => cases rm with
        | mem _ => cases hm
        | reg r => rcases hm with ⟨rfl, hic, hosz, heosz, _, _, hops, hr0, hm0⟩
                   exact decPushPop L pc false r hic hosz heosz hops hr0 hm0
      | pop d => cases d with | mem _ => cases hm | reg r =>
        rcases hm with ⟨rfl, hic, hosz, heosz, _, _, hops, hr0, hm0⟩
        exact decPushPop L pc true r hic hosz heosz hops hr0 hm0
      | ret =>
        rcases hm with ⟨rfl, hic, hosz, hp66, heosz, hops⟩
        refine ⟨{ len := x.len, instr := .regular .W64 .W64 .ret }, ?_, rfl, fun _ _ _ => rfl⟩
        dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz, hp66, heosz]; rfl
      | prefetch hint _ =>
        rcases hm with ⟨rfl, hic, hosz, o0, m, hops, hmem, _, _⟩
        refine ⟨{ len := x.len,
                  instr := .regular .W64 .W64 (.prefetch hint ⟨none, none, .int64 0⟩) },
          ?_, rfl, fun _ _ _ => rfl⟩
        cases hint <;> (
          dsimp only at hic; dsimp only [decodeToKrakenBody]; rw [hic, hops, hosz]
          simp [hmem]; rfl)
      | nop len =>
        rcases hm with ⟨rfl, h1, h9, hlenEq, hic, hlo, hhi⟩
        refine ⟨{ len := x.len, instr := .regular .W64 .W64 (.nop x.len) }, ?_, rfl,
          fun _ _ _ => rfl⟩
        dsimp only [decodeToKrakenBody]
        rw [hlenEq, hic]
        by_cases h2 : len ≤ 2
        · obtain ⟨hops, _⟩ := hlo h2
          simp only [h1, h9, h2, hops, decide_true, Bool.true_and, ↓reduceIte,
            List.isEmpty_nil]; rfl
        · have h3 : 3 ≤ len := by omega
          obtain ⟨o0, m, hops, hm0, _⟩ := hhi h3
          simp only [h1, h9, h2, hops, hm0, decide_true, Bool.true_and, ↓reduceIte,
            Option.isSome_some]; rfl
      | movs _ | stos _ | cld | std | rcr _ _ | rcl _ _ | nopalign _ _ => cases hm

private theorem decodeToKraken_of_xedMatches (L : Labels) {x : XedDecodedInst} {ins : _root_.Instr}
    {pc : Int64} {sz : Nat} (hc : XedOpsClean x.ops) (hno : noBareRelLabelInstr ins = true)
    (hm : XedMatchesKraken x ins pc sz L.label) :
    ∃ dec : DecodedX64Step, decodeToKraken x = some dec ∧ dec.len = sz ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat sz⟩ next jmp =
        @Instr.interp L ins st ⟨pc, pc + Int64.ofNat sz⟩ next jmp := by
  have hp := decodePrefixOk_of_xedMatches hm
  obtain ⟨dec, hb, hlen, hi⟩ := decodeToKrakenBody_of_xedMatches L hc hno hm
  exact ⟨dec, by simp [decodeToKraken, hp, hb], hlen, hi⟩

/-- Every instruction produced by `decodeToKraken` satisfies `dirClean` (never emits `DF`/`MXCSR`
or string ops). -/
public theorem dirClean_of_decodeToKraken {x : XedDecodedInst} {dec : DecodedX64Step}
    (h : decodeToKraken x = some dec) : dirClean (.instr dec.instr) = true := by
  unfold decodeToKraken at h
  split at h
  · unfold decodeToKrakenBody at h
    obtain ⟨s, _, hs⟩ := Option.bind_eq_some_iff.mp h
    unfold guardDirClean at hs
    cases hc : dirClean (.instr s.instr) with
    | false => simp [hc] at hs
    | true => simp [hc] at hs; subst hs; exact hc
  · cases h

/-- Constructive decoder completeness & semantic equivalence against
`XedKrakenDecodeRel` (`<= std3`). -/
public theorem decodeToKraken_of_decodeRel (L : Labels) {bs : List UInt8} {sz : Nat}
    {ins : _root_.Instr} {pc : Int64} (hno : noBareRelLabelInstr ins = true)
    (hrel : XedKrakenDecodeRel bs sz ins pc L.label) :
    ∃ (x : XedDecodedInst) (dec : DecodedX64Step),
      decodeXed? (ByteArray.mk bs.toArray) = some x ∧ decodeToKraken x = some dec ∧
      dec.len = sz ∧ ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat sz⟩ next jmp =
        @Instr.interp L ins st ⟨pc, pc + Int64.ofNat sz⟩ next jmp := by
  obtain ⟨x, hxDec, hxMat⟩ := hrel
  obtain ⟨dec, hk, hlen, hi⟩ :=
    decodeToKraken_of_xedMatches L (xedDecodes_opsClean hxDec) hno hxMat
  exact ⟨x, dec, decodeXed?_complete hxDec, hk, hlen, hi⟩

/-- **Prefix-Free x86-64 Decode Determinism (`<= std3`):** variable byte lengths and interpreted
step semantics `@Instr.interp` are uniquely determined across all `XedKrakenDecodeRel` derivations
with `noBareRelLabelInstr`. -/
public theorem xedKrakenDecodeRel_deterministic {bs : List UInt8} {sz₁ sz₂ : Nat}
    {ins₁ ins₂ : _root_.Instr} {pc : Int64} {labels₁ labels₂ : Kraken.Label → Int64}
    (hno₁ : noBareRelLabelInstr ins₁ = true) (hno₂ : noBareRelLabelInstr ins₂ = true)
    (h₁ : XedKrakenDecodeRel bs sz₁ ins₁ pc labels₁)
    (h₂ : XedKrakenDecodeRel bs sz₂ ins₂ pc labels₂) :
    sz₁ = sz₂ ∧ ∀ st next jmp,
      @Instr.interp ⟨fun l => some (labels₁ l)⟩ ins₁ st ⟨pc, pc + Int64.ofNat sz₁⟩ next jmp =
      @Instr.interp ⟨fun l => some (labels₂ l)⟩ ins₂ st ⟨pc, pc + Int64.ofNat sz₂⟩ next jmp := by
  obtain ⟨x₁, dec₁, hx₁, hk₁, hl₁, ht₁⟩ :=
    decodeToKraken_of_decodeRel ⟨fun l => some (labels₁ l)⟩ hno₁ h₁
  obtain ⟨x₂, dec₂, hx₂, hk₂, hl₂, ht₂⟩ :=
    decodeToKraken_of_decodeRel ⟨fun l => some (labels₂ l)⟩ hno₂ h₂
  rw [hx₁] at hx₂; cases Option.some.inj hx₂; rw [hk₁] at hk₂; cases Option.some.inj hk₂
  have hsz : sz₁ = sz₂ := hl₁.symm.trans hl₂; subst hsz
  exact ⟨rfl, fun st next jmp => (ht₁ st next jmp).symm.trans (ht₂ st next jmp)⟩
end LeanQbe.T.Amd64.Native
