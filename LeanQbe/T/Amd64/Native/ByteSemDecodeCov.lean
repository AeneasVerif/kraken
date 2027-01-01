module

public import LeanQbe.T.Amd64.AsmV2.Sound
public import LeanQbe.T.Amd64.AsmV2.RuleTableData
meta import Lean.Elab.Tactic

/-!
# x86-64 XED Coverage & Pairwise Rule Disjointness (`ByteSemDecodeCov`)

Kernel-verified (`t_kernel_rfl`, `<= std3`) coverage of all `292` Intel XED blocks
(`chunkCov0..17` via single-pass tail-recursive `checkChunkCovered`) and pairwise rule
disjointness (`chunkDisj0..17`, `chunkDisjVecSse`, `chunkDisjVecAvx`), plus prefix-matching
predicates (`bytesMatchOpcodes`, `descMatchesPrefix`, `descsCompat_of_matches`) and
`noBareRelLabel*` predicates re-exported by `LeanQbe.T.Amd64.Native.ByteSemDecode`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2 Kraken.X64

section KernelRfl

open Lean Meta Elab Tactic

private meta def tKernelRflTac : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some (α, lhs, rhs) := tgt.eq?
    | throwError "t_kernel_rfl: goal is not an equality{indentExpr tgt}"
  if lhs.hasExprMVar || rhs.hasExprMVar then
    throwError "t_kernel_rfl: goal still contains metavariables{indentExpr tgt}"
  let u ← getLevel α
  goal.assign (mkApp2 (mkConst ``Eq.refl [u]) α lhs)
  replaceMainGoal []

end KernelRfl

local syntax "t_kernel_rfl" : tactic
local elab_rules : tactic
  | `(tactic| t_kernel_rfl) => tKernelRflTac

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

/-- Check whether `XedFormDesc` matches the deterministic spine `(sp, mp, env₁)` and
opcode/ModRM/SRM prefix bytes at `off₀`. -/
@[expose] public def descMatchesPrefix (d : XedFormDesc) (sp : XedSpace) (mp : Nat)
    (env₁ : FieldEnv) (bytes : ByteArray) (off₀ : Nat) : Bool :=
  (descSpace d == sp) &&
  (d.mapNo == mp) &&
  d.key.req66?.all (· == (env₁.get "OSZ" == 1)) &&
  (!d.key.reqF3 || env₁.get "REP" == 3) &&
  (if iclassRequiresRep0 d.key.iclass then env₁.get "REP" == 0 else true) &&
  d.key.reqRexW?.all (· == (env₁.get "REXW" == 1)) &&
  (if d.key.isVex || rolesUseZmm d.roles then d.key.vexPp == env₁.get "VEX_PREFIX" else true) &&
  (if rolesUseZmm d.roles then env₁.get "VL" == 2
   else if d.key.isVex && !isVexLigIclass d.key.iclass then
    env₁.get "VL" == (if rolesUseYmm d.roles then 1 else 0) else true) &&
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

/-- True iff `t` rejects 64-bit non-REX2 execution (`MODE != 2` or `REX2 = 1`). -/
@[expose] public def tokIsNon64OrRex2 : XedPatTok → Bool
  | .guard fld op v =>
    (fld == "MODE" && op == .neq && v == 2) || (fld == "REX2" && op == .eq && v == 1)
  | _ => false

/-- True iff `form` carries a guard `MODE != 2` or `REX2 = 1` impossible after `evalSpinePrefix`. -/
@[expose] public def formIsNon64OrRex2 (form : XedForm) : Bool :=
  form.pattern.any tokIsNon64OrRex2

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

@[expose] public def checkFormCovered (ci : Nat) (chunkRules : List XedRuleEntry) (bi fi : Nat)
    (form : XedForm) : Bool :=
  formPrefixSafe form &&
  (formIsNon64OrRex2 form ||
    match extractFormDesc form with
    | none => false
    | some d =>
      (if d.key.isVex || rolesUseZmm d.roles then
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

/-- Single-pass coverage check over parsed forms of one XED block. -/
@[expose] public def checkFormsCovered (ci : Nat) (chunkRules : List XedRuleEntry)
    (bi : Nat) : Nat → List XedForm → Bool
  | _, [] => true
  | fi, form :: rest =>
    checkFormCovered ci chunkRules bi fi form &&
    checkFormsCovered ci chunkRules bi (fi + 1) rest

/-- Single-pass coverage check over all blocks in one XED chunk. -/
@[expose] public def checkChunkBlocksCovered (ci : Nat) (chunkRules : List XedRuleEntry) :
    Nat → List (String × List String) → Bool
  | _, [] => true
  | bi, (_, lines) :: rest =>
    (match lines with
     | [] => false
     | a :: lrest =>
       rawBlockNoNewline (a :: lrest) &&
       match parseXedLinesAux "" "" none none []
           ((a :: lrest).map (·.toByteArray.data.toList)) with
       | .error _ => false
       | .ok forms => checkFormsCovered ci chunkRules bi 0 forms) &&
    checkChunkBlocksCovered ci chunkRules (bi + 1) rest

@[expose] public def checkChunkCovered (ci : Nat) (chunk : List (String × List String))
    (chunkRules : List XedRuleEntry) : Bool :=
  checkChunkBlocksCovered ci chunkRules 0 chunk

private def checkPatGuards (d : XedFormDesc) (pat : List XedPatTok) : Bool :=
  let okScan :=
    if d.key.isVex || rolesUseZmm d.roles || iclassRequiresRep0 d.key.iclass then
      match scanPatToks {} pat with
      | some st =>
        (!(d.key.isVex || rolesUseZmm d.roles) || st.seenVexPp) &&
        (!iclassRequiresRep0 d.key.iclass || st.seenRep0)
      | none => false
    else true
  let okNovsr :=
    if d.reqNovsr then
      (pat.any fun | .guard "VEXDEST3" .eq 1 => true | _ => false) &&
      (pat.any fun | .guard "VEXDEST210" .eq 7 => true | _ => false)
    else true
  okScan && okNovsr

private def checkFormFast (ci bi fi : Nat) (blkRules : List XedRuleEntry)
    (form : XedForm) : Bool :=
  formPrefixSafe form &&
  (formIsNon64OrRex2 form ||
    match extractFormDesc form with
    | none => false
    | some d =>
      checkPatGuards d form.pattern &&
      blkRules.any fun e =>
        e.chunkIdx == ci && e.blkInChunk == bi && e.formIdx == fi && eqFormDesc e.desc d)

private def checkFormsFast (ci bi : Nat) (blkRules : List XedRuleEntry) :
    Nat → List XedForm → Bool
  | _, [] => true
  | fi, form :: rest =>
    checkFormFast ci bi fi blkRules form &&
    checkFormsFast ci bi blkRules (fi + 1) rest

private def checkChunkBlocksFast (ci : Nat) (chunkRules : List XedRuleEntry) :
    Nat → List (String × List String) → Bool
  | _, [] => true
  | bi, (_, lines) :: rest =>
    (match lines with
     | [] => false
     | a :: lrest =>
       let bss := (a :: lrest).map (·.toByteArray.data.toList)
       bss.all (fun bs => !(bs.any (· == 10))) &&
       match parseXedLinesAux "" "" none none [] bss with
       | .error _ => false
       | .ok forms =>
         let blkRules := chunkRules.filter fun e => e.chunkIdx == ci && e.blkInChunk == bi
         checkFormsFast ci bi blkRules 0 forms) &&
    checkChunkBlocksFast ci chunkRules (bi + 1) rest

private theorem checkFormCovered_of_fast {ci bi fi : Nat} {chunkRules : List XedRuleEntry}
    {form : XedForm}
    (h : checkFormFast ci bi fi
      (chunkRules.filter fun e => e.chunkIdx == ci && e.blkInChunk == bi) form = true) :
    checkFormCovered ci chunkRules bi fi form = true := by
  dsimp only [checkFormFast] at h
  dsimp only [checkFormCovered]
  obtain ⟨hsafe, hbody⟩ := Bool.and_eq_true _ _ |>.mp h
  refine Bool.and_eq_true _ _ |>.mpr ⟨hsafe, ?_⟩
  rcases Bool.or_eq_true _ _ |>.mp hbody with hnon | hrest
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hnon)
  · apply Bool.or_eq_true _ _ |>.mpr; apply Or.inr
    cases hd : extractFormDesc form with
    | none => rw [hd] at hrest; cases hrest
    | some d =>
      rw [hd] at hrest; dsimp only at hrest ⊢
      obtain ⟨hpg, hany⟩ := Bool.and_eq_true _ _ |>.mp hrest
      obtain ⟨hscan, hnovsr⟩ := Bool.and_eq_true _ _ |>.mp hpg
      refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
      · refine Bool.and_eq_true _ _ |>.mpr ⟨Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩, ?_⟩
        · cases hv : (d.key.isVex || rolesUseZmm d.roles)
          · rfl
          · simp only [hv, Bool.true_or, ↓reduceIte, Bool.not_true, Bool.false_or] at hscan
            cases hs : scanPatToks {} form.pattern with
            | none => rw [hs] at hscan; cases hscan
            | some st =>
              rw [hs] at hscan; exact (Bool.and_eq_true _ _ |>.mp hscan).1
        · cases hr : iclassRequiresRep0 d.key.iclass
          · rfl
          · simp only [hr, Bool.or_true, ↓reduceIte, Bool.not_true, Bool.false_or] at hscan
            cases hs : scanPatToks {} form.pattern with
            | none => rw [hs] at hscan; cases hscan
            | some st =>
              rw [hs] at hscan; exact (Bool.and_eq_true _ _ |>.mp hscan).2
        · exact hnovsr
      · obtain ⟨e, heF, hp⟩ := List.any_eq_true.mp hany
        exact List.any_eq_true.mpr ⟨e, (List.mem_filter.mp heF).1, hp⟩

private theorem checkFormsCovered_of_fast {ci bi : Nat} {chunkRules : List XedRuleEntry} :
    ∀ {fi0 : Nat} {forms : List XedForm},
      checkFormsFast ci bi
        (chunkRules.filter fun e => e.chunkIdx == ci && e.blkInChunk == bi) fi0 forms = true →
      checkFormsCovered ci chunkRules bi fi0 forms = true
  | _, [], _ => rfl
  | fi0, form :: rest, h => by
    dsimp only [checkFormsFast, checkFormsCovered] at h ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨checkFormCovered_of_fast h1, checkFormsCovered_of_fast h2⟩

private theorem checkChunkBlocksCovered_of_fast {ci : Nat} {chunkRules : List XedRuleEntry} :
    ∀ {bi0 : Nat} {chunk : List (String × List String)},
      checkChunkBlocksFast ci chunkRules bi0 chunk = true →
      checkChunkBlocksCovered ci chunkRules bi0 chunk = true
  | _, [], _ => rfl
  | bi0, (_, lines) :: rest, h => by
    dsimp only [checkChunkBlocksFast, checkChunkBlocksCovered] at h ⊢
    obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
    refine Bool.and_eq_true _ _ |>.mpr ⟨?_, checkChunkBlocksCovered_of_fast h2⟩
    cases lines with
    | nil => cases h1
    | cons a lrest =>
      dsimp only at h1 ⊢
      obtain ⟨hraw, hp⟩ := Bool.and_eq_true _ _ |>.mp h1
      refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
      · rw [List.all_map] at hraw; exact hraw
      · cases hok : parseXedLinesAux "" "" none none []
            ((a :: lrest).map (·.toByteArray.data.toList)) with
        | error _ => rw [hok] at hp; cases hp
        | ok forms =>
          rw [hok] at hp
          exact checkFormsCovered_of_fast hp

private theorem fastCov0 :
    checkChunkBlocksFast 0 ruleChunk0 0 (xedSubsetRawChunks[0]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov0 :
    checkChunkCovered 0 (xedSubsetRawChunks[0]'(by decide)) ruleChunk0 = true :=
  checkChunkBlocksCovered_of_fast fastCov0
private theorem fastCov1 :
    checkChunkBlocksFast 1 ruleChunk1 0 (xedSubsetRawChunks[1]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov1 :
    checkChunkCovered 1 (xedSubsetRawChunks[1]'(by decide)) ruleChunk1 = true :=
  checkChunkBlocksCovered_of_fast fastCov1
private theorem fastCov2 :
    checkChunkBlocksFast 2 ruleChunk2 0 (xedSubsetRawChunks[2]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov2 :
    checkChunkCovered 2 (xedSubsetRawChunks[2]'(by decide)) ruleChunk2 = true :=
  checkChunkBlocksCovered_of_fast fastCov2
private theorem fastCov3 :
    checkChunkBlocksFast 3 ruleChunk3 0 (xedSubsetRawChunks[3]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov3 :
    checkChunkCovered 3 (xedSubsetRawChunks[3]'(by decide)) ruleChunk3 = true :=
  checkChunkBlocksCovered_of_fast fastCov3
private theorem fastCov4 :
    checkChunkBlocksFast 4 ruleChunk4 0 (xedSubsetRawChunks[4]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov4 :
    checkChunkCovered 4 (xedSubsetRawChunks[4]'(by decide)) ruleChunk4 = true :=
  checkChunkBlocksCovered_of_fast fastCov4
private theorem fastCov5 :
    checkChunkBlocksFast 5 ruleChunk5 0 (xedSubsetRawChunks[5]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov5 :
    checkChunkCovered 5 (xedSubsetRawChunks[5]'(by decide)) ruleChunk5 = true :=
  checkChunkBlocksCovered_of_fast fastCov5
private theorem fastCov6 :
    checkChunkBlocksFast 6 ruleChunk6 0 (xedSubsetRawChunks[6]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov6 :
    checkChunkCovered 6 (xedSubsetRawChunks[6]'(by decide)) ruleChunk6 = true :=
  checkChunkBlocksCovered_of_fast fastCov6
private theorem fastCov7 :
    checkChunkBlocksFast 7 ruleChunk7 0 (xedSubsetRawChunks[7]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov7 :
    checkChunkCovered 7 (xedSubsetRawChunks[7]'(by decide)) ruleChunk7 = true :=
  checkChunkBlocksCovered_of_fast fastCov7
private theorem fastCov8 :
    checkChunkBlocksFast 8 ruleChunk8 0 (xedSubsetRawChunks[8]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov8 :
    checkChunkCovered 8 (xedSubsetRawChunks[8]'(by decide)) ruleChunk8 = true :=
  checkChunkBlocksCovered_of_fast fastCov8
private theorem fastCov9 :
    checkChunkBlocksFast 9 ruleChunk9 0 (xedSubsetRawChunks[9]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov9 :
    checkChunkCovered 9 (xedSubsetRawChunks[9]'(by decide)) ruleChunk9 = true :=
  checkChunkBlocksCovered_of_fast fastCov9
private theorem fastCov10 :
    checkChunkBlocksFast 10 ruleChunk10 0 (xedSubsetRawChunks[10]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov10 :
    checkChunkCovered 10 (xedSubsetRawChunks[10]'(by decide)) ruleChunk10 = true :=
  checkChunkBlocksCovered_of_fast fastCov10
private theorem fastCov11 :
    checkChunkBlocksFast 11 ruleChunk11 0 (xedSubsetRawChunks[11]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov11 :
    checkChunkCovered 11 (xedSubsetRawChunks[11]'(by decide)) ruleChunk11 = true :=
  checkChunkBlocksCovered_of_fast fastCov11
private theorem fastCov12 :
    checkChunkBlocksFast 12 ruleChunk12 0 (xedSubsetRawChunks[12]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov12 :
    checkChunkCovered 12 (xedSubsetRawChunks[12]'(by decide)) ruleChunk12 = true :=
  checkChunkBlocksCovered_of_fast fastCov12
private theorem fastCov13 :
    checkChunkBlocksFast 13 (ruleChunk13 ++ ruleChunkVecSse) 0
      (xedSubsetRawChunks[13]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov13 :
    checkChunkCovered 13 (xedSubsetRawChunks[13]'(by decide))
      (ruleChunk13 ++ ruleChunkVecSse) = true :=
  checkChunkBlocksCovered_of_fast fastCov13
private theorem fastCov14 :
    checkChunkBlocksFast 14 ruleChunk14 0 (xedSubsetRawChunks[14]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov14 :
    checkChunkCovered 14 (xedSubsetRawChunks[14]'(by decide)) ruleChunk14 = true :=
  checkChunkBlocksCovered_of_fast fastCov14
private theorem fastCov15 :
    checkChunkBlocksFast 15 ruleChunk15 0 (xedSubsetRawChunks[15]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov15 :
    checkChunkCovered 15 (xedSubsetRawChunks[15]'(by decide)) ruleChunk15 = true :=
  checkChunkBlocksCovered_of_fast fastCov15
private theorem fastCov16 :
    checkChunkBlocksFast 16 ruleChunk16 0 (xedSubsetRawChunks[16]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov16 :
    checkChunkCovered 16 (xedSubsetRawChunks[16]'(by decide)) ruleChunk16 = true :=
  checkChunkBlocksCovered_of_fast fastCov16
private theorem fastCov17 :
    checkChunkBlocksFast 17 (ruleChunk17 ++ ruleChunkVecAvx) 0
      (xedSubsetRawChunks[17]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov17 :
    checkChunkCovered 17 (xedSubsetRawChunks[17]'(by decide))
      (ruleChunk17 ++ ruleChunkVecAvx) = true :=
  checkChunkBlocksCovered_of_fast fastCov17
private theorem fastCov18 :
    checkChunkBlocksFast 18 ruleChunkVecF64 0
      (xedSubsetRawChunks[18]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov18 :
    checkChunkCovered 18 (xedSubsetRawChunks[18]'(by decide)) ruleChunkVecF64 = true :=
  checkChunkBlocksCovered_of_fast fastCov18
private theorem fastCov19 :
    checkChunkBlocksFast 19 ruleChunkVecAvx2Bit 0
      (xedSubsetRawChunks[19]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov19 :
    checkChunkCovered 19 (xedSubsetRawChunks[19]'(by decide)) ruleChunkVecAvx2Bit = true :=
  checkChunkBlocksCovered_of_fast fastCov19
private theorem fastCov20 :
    checkChunkBlocksFast 20 ruleChunkVecAvx2Pd 0
      (xedSubsetRawChunks[20]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov20 :
    checkChunkCovered 20 (xedSubsetRawChunks[20]'(by decide)) ruleChunkVecAvx2Pd = true :=
  checkChunkBlocksCovered_of_fast fastCov20
private theorem fastCov21 :
    checkChunkBlocksFast 21 ruleChunkVecEvex 0
      (xedSubsetRawChunks[21]'(by decide)) = true := by
  t_kernel_rfl
public theorem chunkCov21 :
    checkChunkCovered 21 (xedSubsetRawChunks[21]'(by decide)) ruleChunkVecEvex = true :=
  checkChunkBlocksCovered_of_fast fastCov21

/-! ## 2. Pairwise Disjointness of All `409` XED Rules -/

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
  (descSpace d₁ == descSpace d₂) &&
  (d₁.mapNo == d₂.mapNo) &&
  optCompat d₁.key.req66? d₂.key.req66? &&
  (if (d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
      (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass) then false else true) &&
  optCompat d₁.key.reqRexW? d₂.key.reqRexW? &&
  (!(d₁.key.isVex || rolesUseZmm d₁.roles) || d₁.key.vexPp == d₂.key.vexPp) &&
  (!(d₁.key.isVex && !rolesUseZmm d₁.roles) || isVexLigIclass d₁.key.iclass ||
    isVexLigIclass d₂.key.iclass || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) &&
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

private def descsCompatFast (d₁ d₂ : XedFormDesc) : Bool :=
  opcodesCompat d₁.key.opcodes d₁.key.srmBase? d₂.key.opcodes d₂.key.srmBase? &&
  (descSpace d₁ == descSpace d₂) &&
  (d₁.mapNo == d₂.mapNo) &&
  optCompat d₁.key.req66? d₂.key.req66? &&
  (if (d₁.key.reqF3 && iclassRequiresRep0 d₂.key.iclass) ||
      (d₂.key.reqF3 && iclassRequiresRep0 d₁.key.iclass) then false else true) &&
  optCompat d₁.key.reqRexW? d₂.key.reqRexW? &&
  (!(d₁.key.isVex || rolesUseZmm d₁.roles) || d₁.key.vexPp == d₂.key.vexPp) &&
  (!(d₁.key.isVex && !rolesUseZmm d₁.roles) || isVexLigIclass d₁.key.iclass ||
    isVexLigIclass d₂.key.iclass || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) &&
  (if d₁.key.opcodes.length == d₂.key.opcodes.length &&
      d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone then
    optCompat d₁.key.modIs3? d₂.key.modIs3? &&
    optCompat d₁.key.regFixed? d₂.key.regFixed?
  else true)

private theorem bool_pull8 (a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool) :
    (a1 && a2 && a3 && a4 && a5 && a6 && a7 && a8 && a9) =
    (a8 && a1 && a2 && a3 && a4 && a5 && a6 && a7 && a9) := by
  cases a8 <;> simp [Bool.and_assoc]

private theorem descsCompat_eq_fast (d₁ d₂ : XedFormDesc) :
    descsCompat d₁ d₂ = descsCompatFast d₁ d₂ := by
  dsimp only [descsCompat, descsCompatFast]; exact bool_pull8 _ _ _ _ _ _ _ _ _

private def entryPairFast (e₁ e₂ : XedRuleEntry) : Bool :=
  entryIdEq e₁ e₂ || !descsCompatFast e₁.desc e₂.desc

private def effByte? (e : XedRuleEntry) : Option Nat :=
  if e.desc.key.srmBase?.isSome then none
  else match e.desc.key.opcodes with
    | [] => none
    | [b0] => if b0 == 0x0F then none else some b0.toNat
    | b0 :: b1 :: _ => some (if b0 == 0x0F then b1.toNat else b0.toNat)

private structure Buckets4 (α : Type) where
  b0 : α
  b1 : α
  b2 : α
  b3 : α

private def Buckets4.mkAll {α : Type} (v : α) : Buckets4 α := ⟨v, v, v, v⟩

private def Buckets4.get {α : Type} (i : Nat) (b : Buckets4 α) : α :=
  match i with
  | 0 => b.b0
  | 1 => b.b1
  | 2 => b.b2
  | _ => b.b3

private def Buckets4.modify {α : Type} (i : Nat) (f : α → α) (b : Buckets4 α) : Buckets4 α :=
  match i with
  | 0 => { b with b0 := f b.b0 }
  | 1 => { b with b1 := f b.b1 }
  | 2 => { b with b2 := f b.b2 }
  | _ => { b with b3 := f b.b3 }

private def Buckets4.all {α : Type} (p : α → Bool) (b : Buckets4 α) : Bool :=
  p b.b0 && p b.b1 && p b.b2 && p b.b3

private theorem Buckets4.get_modify_eq {α : Type} (i : Nat) (f : α → α) (b : Buckets4 α) :
    (b.modify i f).get i = f (b.get i) := by
  match i with
  | 0 | 1 | 2 | _ + 3 => rfl

private theorem Buckets4.get_modify_ne {α : Type} {i j : Nat} (hi : i < 4) (hj : j < 4)
    (hne : i ≠ j) (f : α → α) (b : Buckets4 α) :
    (b.modify i f).get j = b.get j := by
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hne
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => rfl
  | 0, 3 | 1, 3 | 2, 3 | 3, 0 | 3, 1 | 3, 2 => rfl
  | _ + 3, _ + 3 => omega
  | _ + 4, _ | _, _ + 4 => omega

private theorem Buckets4.all_get {α : Type} {p : α → Bool} {b : Buckets4 α}
    (hall : b.all p = true) (i : Nat) : p (b.get i) = true := by
  dsimp only [Buckets4.all] at hall
  obtain ⟨h012, h3⟩ := Bool.and_eq_true _ _ |>.mp hall
  obtain ⟨h01, h2⟩ := Bool.and_eq_true _ _ |>.mp h012
  obtain ⟨h0, h1⟩ := Bool.and_eq_true _ _ |>.mp h01
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => exact h3

private def pairwiseOk : List XedRuleEntry → Bool
  | [] => true
  | e :: rest =>
    rest.all (fun e₂ => entryPairFast e e₂ && entryPairFast e₂ e) && pairwiseOk rest

private theorem entryPairFast_self (e : XedRuleEntry) : entryPairFast e e = true := by
  simp [entryPairFast, entryIdEq]

private theorem pairwiseOk_mem : ∀ {l : List XedRuleEntry},
    pairwiseOk l = true → ∀ e₁ ∈ l, ∀ e₂ ∈ l, entryPairFast e₁ e₂ = true
  | [], _, _, h, _, _ => nomatch h
  | x :: xs, hp, e₁, h1, e₂, h2 => by
    dsimp only [pairwiseOk] at hp
    obtain ⟨hall, hrest⟩ := Bool.and_eq_true _ _ |>.mp hp
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact entryPairFast_self _
    · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall _ h2')).1
    · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall _ h1')).2
    · exact pairwiseOk_mem hrest _ h1' _ h2'

private abbrev B256 := Buckets4 (Buckets4 (Buckets4 (Buckets4 (List XedRuleEntry))))

private def emptyB256 : B256 :=
  let b1 := Buckets4.mkAll ([] : List XedRuleEntry)
  let b2 := Buckets4.mkAll b1
  let b3 := Buckets4.mkAll b2
  Buckets4.mkAll b3

private def getB256 (t : B256) (k : Nat) : List XedRuleEntry :=
  (((t.get (k / 64)).get ((k / 16) % 4)).get ((k / 4) % 4)).get (k % 4)

private def insertB256 (k : Nat) (e : XedRuleEntry) (t : B256) : B256 :=
  t.modify (k / 64) fun c1 =>
    c1.modify ((k / 16) % 4) fun c2 =>
      c2.modify ((k / 4) % 4) fun c3 =>
        c3.modify (k % 4) (e :: ·)

private theorem getB256_insert_self (k : Nat) (e : XedRuleEntry) (t : B256) :
    getB256 (insertB256 k e t) k = e :: getB256 t k := by
  dsimp only [getB256, insertB256]
  rw [Buckets4.get_modify_eq, Buckets4.get_modify_eq, Buckets4.get_modify_eq,
    Buckets4.get_modify_eq]

private theorem getB256_insert_ne {k₁ k₂ : Nat} (hk₁ : k₁ < 256) (hk₂ : k₂ < 256)
    (hne : k₁ ≠ k₂) (e : XedRuleEntry) (t : B256) :
    getB256 (insertB256 k₁ e t) k₂ = getB256 t k₂ := by
  dsimp only [getB256, insertB256]
  by_cases h0 : k₁ / 64 = k₂ / 64
  · rw [h0, Buckets4.get_modify_eq]
    by_cases h1 : (k₁ / 16) % 4 = (k₂ / 16) % 4
    · rw [h1, Buckets4.get_modify_eq]
      by_cases h2 : (k₁ / 4) % 4 = (k₂ / 4) % 4
      · rw [h2, Buckets4.get_modify_eq]
        have h3 : k₁ % 4 ≠ k₂ % 4 := by omega
        exact Buckets4.get_modify_ne (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h3 _ _
      · rw [Buckets4.get_modify_ne (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2]
    · rw [Buckets4.get_modify_ne (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1]
  · rw [Buckets4.get_modify_ne (by omega) (by omega) h0]

private def insertB256Step (acc : List XedRuleEntry × B256) (e : XedRuleEntry) :
    List XedRuleEntry × B256 :=
  match effByte? e with
  | none => (e :: acc.1, acc.2)
  | some k => (acc.1, insertB256 k e acc.2)

private def foldB256 (chunks : List (List XedRuleEntry)) : List XedRuleEntry × B256 :=
  chunks.foldl (fun acc ch => ch.foldl insertB256Step acc) ([], emptyB256)

private def rulesDisjB256 : Bool :=
  let fb := foldB256 ruleChunksList
  (ruleChunksList.all fun ch => ch.all fun e₂ =>
    fb.1.all fun e₁ => entryPairFast e₁ e₂ && entryPairFast e₂ e₁) &&
  fb.2.all fun c1 => c1.all fun c2 => c2.all fun c3 => c3.all pairwiseOk

private theorem rulesDisjB256_ok : rulesDisjB256 = true := by t_kernel_rfl

private theorem effByte?_lt {e : XedRuleEntry} {k : Nat} (hk : effByte? e = some k) :
    k < 256 := by
  dsimp only [effByte?] at hk
  cases hs : e.desc.key.srmBase?.isSome
  · rw [hs] at hk
    rcases ho : e.desc.key.opcodes with _ | ⟨b0, _ | ⟨b1, r⟩⟩
    · rw [ho] at hk; cases hk
    · rw [ho] at hk; dsimp only at hk
      by_cases hb : (b0 == 0x0F) = true
      · rw [hb] at hk; cases hk
      · rw [Bool.eq_false_iff.mpr hb] at hk; cases hk; exact b0.toBitVec.isLt
    · rw [ho] at hk; cases hk
      by_cases hb : (b0 == 0x0F) = true
      · simp [hb]; exact b1.toBitVec.isLt
      · simp [Bool.eq_false_iff.mpr hb]; exact b0.toBitVec.isLt
  · rw [hs] at hk; cases hk

private theorem opcodesCompat_none_of_effByte_ne {e₁ e₂ : XedRuleEntry} {k₁ k₂ : Nat}
    (hk₁ : effByte? e₁ = some k₁) (hk₂ : effByte? e₂ = some k₂) (hne : k₁ ≠ k₂) :
    opcodesCompat e₁.desc.key.opcodes none e₂.desc.key.opcodes none = false ∧
    e₁.desc.key.srmBase? = none ∧ e₂.desc.key.srmBase? = none := by
  dsimp only [effByte?] at hk₁ hk₂
  cases hs1 : e₁.desc.key.srmBase? <;> cases hs2 : e₂.desc.key.srmBase?
  · refine ⟨?_, rfl, rfl⟩
    simp only [hs1, hs2, Option.isSome_none] at hk₁ hk₂
    rcases ho1 : e₁.desc.key.opcodes with _ | ⟨b0, _ | ⟨b1, r1⟩⟩ <;> rw [ho1] at hk₁
    · cases hk₁
    all_goals rcases ho2 : e₂.desc.key.opcodes with _ | ⟨c0, _ | ⟨c1, r2⟩⟩ <;> rw [ho2] at hk₂
    · cases hk₂
    · dsimp only at hk₁ hk₂
      by_cases hb1 : (b0 == 0x0F) = true; · rw [hb1] at hk₁; cases hk₁
      by_cases hc1 : (c0 == 0x0F) = true; · rw [hc1] at hk₂; cases hk₂
      rw [Bool.eq_false_iff.mpr hb1] at hk₁; rw [Bool.eq_false_iff.mpr hc1] at hk₂
      cases hk₁; cases hk₂
      have hneB : (b0 == c0) = false := Bool.eq_false_iff.mpr fun h =>
        hne (congrArg UInt8.toNat (beq_iff_eq.mp h))
      dsimp only [opcodesCompat]; rw [hneB]; rfl
    · dsimp only at hk₁ hk₂
      by_cases hb1 : (b0 == 0x0F) = true; · rw [hb1] at hk₁; cases hk₁
      rw [Bool.eq_false_iff.mpr hb1] at hk₁; cases hk₁; cases hk₂
      by_cases hbc : (b0 == c0) = true
      · exfalso; have hbEq : b0 = c0 := beq_iff_eq.mp hbc
        subst hbEq; exact hne (by simp [Bool.eq_false_iff.mpr hb1])
      · dsimp only [opcodesCompat]; rw [Bool.eq_false_iff.mpr hbc]; rfl
    · cases hk₂
    · dsimp only at hk₁ hk₂
      by_cases hc1 : (c0 == 0x0F) = true; · rw [hc1] at hk₂; cases hk₂
      rw [Bool.eq_false_iff.mpr hc1] at hk₂; cases hk₁; cases hk₂
      by_cases hbc : (b0 == c0) = true
      · exfalso; have hbEq : b0 = c0 := beq_iff_eq.mp hbc
        subst hbEq; exact hne (by simp [Bool.eq_false_iff.mpr hc1])
      · dsimp only [opcodesCompat]; rw [Bool.eq_false_iff.mpr hbc]; rfl
    · dsimp only at hk₁ hk₂; cases hk₁; cases hk₂
      by_cases hbc : (b0 == c0) = true
      · have hbEq : b0 = c0 := beq_iff_eq.mp hbc; subst hbEq
        by_cases hx : (b0 == 0x0F) = true
        · simp only [hx, ↓reduceIte] at hne
          have hne1 : (b1 == c1) = false := Bool.eq_false_iff.mpr fun h =>
            hne (congrArg UInt8.toNat (beq_iff_eq.mp h))
          dsimp only [opcodesCompat]; rw [beq_self_eq_true, Bool.true_and, hne1]; rfl
        · exfalso; exact hne (by simp [Bool.eq_false_iff.mpr hx])
      · dsimp only [opcodesCompat]; rw [Bool.eq_false_iff.mpr hbc]; rfl
  all_goals simp_all

private theorem entryPairFast_of_effByte_ne {e₁ e₂ : XedRuleEntry} {k₁ k₂ : Nat}
    (hk₁ : effByte? e₁ = some k₁) (hk₂ : effByte? e₂ = some k₂) (hne : k₁ ≠ k₂) :
    entryPairFast e₁ e₂ = true := by
  obtain ⟨hop, hs1, hs2⟩ := opcodesCompat_none_of_effByte_ne hk₁ hk₂ hne
  have hf : descsCompatFast e₁.desc e₂.desc = false := by
    dsimp only [descsCompatFast]; rw [hs1, hs2, hop]; rfl
  simp [entryPairFast, hf]

private def EntryOkB256 (acc : List XedRuleEntry × B256) (e : XedRuleEntry) : Prop :=
  match effByte? e with
  | none => e ∈ acc.1
  | some k => k < 256 ∧ e ∈ getB256 acc.2 k

private theorem insertB256Step_ok_self (acc : List XedRuleEntry × B256) (e : XedRuleEntry) :
    EntryOkB256 (insertB256Step acc e) e := by
  dsimp only [EntryOkB256, insertB256Step]
  cases hk : effByte? e with
  | none => simp [List.mem_cons]
  | some k =>
    refine ⟨effByte?_lt hk, ?_⟩
    dsimp only; rw [getB256_insert_self]; exact List.mem_cons_self

private theorem insertB256Step_ok_pres (acc : List XedRuleEntry × B256)
    (e x : XedRuleEntry) (hx : EntryOkB256 acc x) :
    EntryOkB256 (insertB256Step acc e) x := by
  dsimp only [EntryOkB256, insertB256Step] at hx ⊢
  cases he : effByte? e with
  | none =>
    cases hx' : effByte? x with
    | none => rw [hx'] at hx; exact List.mem_cons_of_mem _ hx
    | some kx => rw [hx'] at hx; exact hx
  | some ke =>
    cases hx' : effByte? x with
    | none => rw [hx'] at hx; exact hx
    | some kx =>
      rw [hx'] at hx; refine ⟨hx.1, ?_⟩; dsimp only
      by_cases hkeq : ke = kx
      · subst hkeq; rw [getB256_insert_self]; exact List.mem_cons_of_mem _ hx.2
      · rw [getB256_insert_ne (effByte?_lt he) hx.1 hkeq]; exact hx.2

private theorem foldl_insertB256Step_ok :
    ∀ (ch : List XedRuleEntry) (acc : List XedRuleEntry × B256) (x : XedRuleEntry),
      (EntryOkB256 acc x ∨ x ∈ ch) → EntryOkB256 (ch.foldl insertB256Step acc) x
  | [], acc, x, hx => hx.elim id fun h => nomatch h
  | e :: rest, acc, x, hx => by
    apply foldl_insertB256Step_ok rest (insertB256Step acc e) x
    rcases hx with hacc | hmem
    · exact Or.inl (insertB256Step_ok_pres acc e x hacc)
    · rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Or.inl (insertB256Step_ok_self acc x)
      · exact Or.inr hrest

private theorem foldB256_chunks_ok :
    ∀ (cs : List (List XedRuleEntry)) (acc : List XedRuleEntry × B256)
      (x : XedRuleEntry),
      (EntryOkB256 acc x ∨ ∃ c ∈ cs, x ∈ c) →
      EntryOkB256 (cs.foldl (fun a ch => ch.foldl insertB256Step a) acc) x
  | [], acc, x, hx => hx.elim id fun ⟨_, h, _⟩ => nomatch h
  | c :: rest, acc, x, hx => by
    apply foldB256_chunks_ok rest _ x
    rcases hx with hacc | ⟨c', hc', hx'⟩
    · exact Or.inl (foldl_insertB256Step_ok c acc x (Or.inl hacc))
    · rcases List.mem_cons.mp hc' with rfl | hrest
      · exact Or.inl (foldl_insertB256Step_ok c' acc x (Or.inr hx'))
      · exact Or.inr ⟨c', hrest, hx'⟩

private theorem allRuleEntries_pair_ok (e₁ e₂ : XedRuleEntry)
    (he₁ : e₁ ∈ allRuleEntries) (he₂ : e₂ ∈ allRuleEntries) :
    entryIdEq e₁ e₂ = true ∨ descsCompat e₁.desc e₂.desc = false := by
  have hr := rulesDisjB256_ok
  dsimp only [rulesDisjB256] at hr
  obtain ⟨hempAll, htblAll⟩ := Bool.and_eq_true _ _ |>.mp hr
  suffices hfast : entryPairFast e₁ e₂ = true by
    dsimp only [entryPairFast] at hfast
    rw [← descsCompat_eq_fast] at hfast
    simpa [Bool.or_eq_true, Bool.not_eq_true'] using hfast
  obtain ⟨c₁, hc₁, hm₁⟩ := List.mem_flatten.mp he₁
  obtain ⟨c₂, hc₂, hm₂⟩ := List.mem_flatten.mp he₂
  have heok₁ : EntryOkB256 (foldB256 ruleChunksList) e₁ :=
    foldB256_chunks_ok ruleChunksList ([], emptyB256) e₁ (Or.inr ⟨c₁, hc₁, hm₁⟩)
  have heok₂ : EntryOkB256 (foldB256 ruleChunksList) e₂ :=
    foldB256_chunks_ok ruleChunksList ([], emptyB256) e₂ (Or.inr ⟨c₂, hc₂, hm₂⟩)
  dsimp only [EntryOkB256] at heok₁ heok₂
  cases hk1 : effByte? e₁ <;> rw [hk1] at heok₁
  · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hempAll c₂ hc₂) e₂ hm₂) e₁ heok₁)).1
  · rename_i k₁
    cases hk2 : effByte? e₂ <;> rw [hk2] at heok₂
    · exact (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp hempAll c₁ hc₁) e₁ hm₁) e₂ heok₂)).2
    · rename_i k₂
      by_cases hkeq : k₁ = k₂
      · have hpair : pairwiseOk (getB256 (foldB256 ruleChunksList).2 k₁) = true := by
          dsimp only [getB256]
          exact Buckets4.all_get (Buckets4.all_get (Buckets4.all_get
            (Buckets4.all_get htblAll _) _) _) _
        exact pairwiseOk_mem hpair e₁ heok₁.2 e₂ (hkeq ▸ heok₂.2)
      · exact entryPairFast_of_effByte_ne hk1 hk2 hkeq

private theorem chunkDisjointAll_of_mem {c : List XedRuleEntry}
    (hc : c ∈ ruleChunksList) : chunkDisjointAll c = true := by
  dsimp only [chunkDisjointAll, chunkDisjointChunk]
  refine List.all_eq_true.mpr fun c₂ hc₂ =>
    List.all_eq_true.mpr fun e₁ he₁ =>
      List.all_eq_true.mpr fun e₂ he₂ => ?_
  rcases allRuleEntries_pair_ok e₁ e₂ (List.mem_flatten.mpr ⟨c, hc, he₁⟩)
      (List.mem_flatten.mpr ⟨c₂, hc₂, he₂⟩) with h | h
  · simp [h]
  · simp [h]

public theorem chunkDisj0 : chunkDisjointAll ruleChunk0 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj1 : chunkDisjointAll ruleChunk1 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj2 : chunkDisjointAll ruleChunk2 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj3 : chunkDisjointAll ruleChunk3 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj4 : chunkDisjointAll ruleChunk4 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj5 : chunkDisjointAll ruleChunk5 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj6 : chunkDisjointAll ruleChunk6 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj7 : chunkDisjointAll ruleChunk7 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj8 : chunkDisjointAll ruleChunk8 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj9 : chunkDisjointAll ruleChunk9 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj10 : chunkDisjointAll ruleChunk10 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj11 : chunkDisjointAll ruleChunk11 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj12 : chunkDisjointAll ruleChunk12 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj13 : chunkDisjointAll ruleChunk13 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj14 : chunkDisjointAll ruleChunk14 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj15 : chunkDisjointAll ruleChunk15 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj16 : chunkDisjointAll ruleChunk16 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisj17 : chunkDisjointAll ruleChunk17 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisjVecSse : chunkDisjointAll ruleChunkVecSse = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisjVecAvx : chunkDisjointAll ruleChunkVecAvx = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisjVecF64 : chunkDisjointAll ruleChunkVecF64 = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisjVecAvx2Bit : chunkDisjointAll ruleChunkVecAvx2Bit = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisjVecAvx2Pd : chunkDisjointAll ruleChunkVecAvx2Pd = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])
public theorem chunkDisjVecEvex : chunkDisjointAll ruleChunkVecEvex = true :=
  chunkDisjointAll_of_mem (by simp [ruleChunksList])

/-! ## 3. Chunk Coverage, Rule Disjointness & Prefix Compatibility Helpers -/

private theorem checkFormsCovered_getElem {ci : Nat} {chunkRules : List XedRuleEntry}
    {bi fi0 : Nat} : ∀ {forms : List XedForm} {fi : Nat} (hfi : fi < forms.length),
    checkFormsCovered ci chunkRules bi fi0 forms = true →
    checkFormCovered ci chunkRules bi (fi0 + fi) (forms[fi]'hfi) = true
  | [], _, hfi, _ => absurd hfi (Nat.not_lt_zero _)
  | _ :: _, 0, _, h => by
    dsimp only [checkFormsCovered] at h
    simpa using (Bool.and_eq_true _ _ |>.mp h).1
  | _ :: rest, k + 1, hfi, h => by
    dsimp only [checkFormsCovered] at h
    have hk := checkFormsCovered_getElem (fi0 := fi0 + 1)
      (Nat.lt_of_succ_lt_succ hfi) (Bool.and_eq_true _ _ |>.mp h).2
    rwa [Nat.add_assoc, Nat.add_comm 1 k] at hk

private theorem checkChunkBlocksCovered_getElem {ci : Nat} {chunkRules : List XedRuleEntry}
    {bi0 : Nat} : ∀ {chunk : List (String × List String)} {bi : Nat} (hbi : bi < chunk.length),
    checkChunkBlocksCovered ci chunkRules bi0 chunk = true →
    ∃ a rest forms,
      (chunk[bi]'hbi).2 = a :: rest ∧
      rawBlockNoNewline (a :: rest) = true ∧
      parseXedLinesAux "" "" none none []
        ((a :: rest).map (·.toByteArray.data.toList)) = .ok forms ∧
      ∀ (fi : Nat) (hfi : fi < forms.length),
        checkFormCovered ci chunkRules (bi0 + bi) fi (forms[fi]'hfi) = true
  | [], _, hbi, _ => absurd hbi (Nat.not_lt_zero _)
  | (_, lines) :: rest, 0, _, h => by
    dsimp only [checkChunkBlocksCovered] at h
    have hcur := (Bool.and_eq_true _ _ |>.mp h).1
    cases lines with
    | nil => cases hcur
    | cons a lrest =>
      dsimp only at hcur
      obtain ⟨hraw, hp⟩ := Bool.and_eq_true _ _ |>.mp hcur
      cases hok : parseXedLinesAux "" "" none none []
          ((a :: lrest).map (·.toByteArray.data.toList)) with
      | error _ => rw [hok] at hp; cases hp
      | ok forms =>
        rw [hok] at hp
        refine ⟨a, lrest, forms, rfl, hraw, hok, fun fi hfi => ?_⟩
        simpa using checkFormsCovered_getElem (fi0 := 0) hfi hp
  | _ :: rest, k + 1, hbi, h => by
    dsimp only [checkChunkBlocksCovered] at h
    obtain ⟨a, lrest, forms, hl, hraw, hok, hcov⟩ :=
      checkChunkBlocksCovered_getElem (bi0 := bi0 + 1)
        (Nat.lt_of_succ_lt_succ hbi) (Bool.and_eq_true _ _ |>.mp h).2
    refine ⟨a, lrest, forms, hl, hraw, hok, fun fi hfi => ?_⟩
    have hc := hcov fi hfi
    rwa [Nat.add_assoc, Nat.add_comm 1 k] at hc

public theorem checkChunkCovered_getElem {ci : Nat} {chunk : List (String × List String)}
    {chunkRules : List XedRuleEntry} {bi : Nat} (hbi : bi < chunk.length)
    (h : checkChunkCovered ci chunk chunkRules = true) :
    ∃ a rest forms,
      (chunk[bi]'hbi).2 = a :: rest ∧
      rawBlockNoNewline (a :: rest) = true ∧
      parseXedLinesAux "" "" none none []
        ((a :: rest).map (·.toByteArray.data.toList)) = .ok forms ∧
      ∀ (fi : Nat) (hfi : fi < forms.length),
        checkFormCovered ci chunkRules bi fi (forms[fi]'hfi) = true := by
  simpa using checkChunkBlocksCovered_getElem (bi0 := 0) hbi h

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
    · refine ⟨0, idx, Nat.zero_lt_succ _, hc, by dsimp only [chunkPrefixSum]; omega, ?_⟩
      simp only [List.flatten_cons, List.map_append]
      rw [List.getElem_append_left (by simpa using hc), List.getElem_map]; rfl
    · have hlt' : idx - c.length < (rest.flatten.map fun p => (p.1, xedJoinLines p.2)).length := by
        simp only [List.length_map]; omega
      obtain ⟨ci, bi, hci, hbi, heq, hget⟩ := exists_chunk_of_flat rest (idx - c.length) hlt'
      refine ⟨ci + 1, bi, Nat.succ_lt_succ hci, hbi, by dsimp only [chunkPrefixSum]; omega, ?_⟩
      simp only [List.flatten_cons, List.map_append]
      rw [List.getElem_append_right (by simp; omega)]
      simpa [List.length_map] using hget

@[expose] public def rulesForChunk : Nat → List XedRuleEntry
  | 0 => ruleChunk0 | 1 => ruleChunk1 | 2 => ruleChunk2 | 3 => ruleChunk3
  | 4 => ruleChunk4 | 5 => ruleChunk5 | 6 => ruleChunk6 | 7 => ruleChunk7
  | 8 => ruleChunk8 | 9 => ruleChunk9 | 10 => ruleChunk10 | 11 => ruleChunk11
  | 12 => ruleChunk12 | 13 => ruleChunk13 ++ ruleChunkVecSse | 14 => ruleChunk14
  | 15 => ruleChunk15 | 16 => ruleChunk16 | 17 => ruleChunk17 ++ ruleChunkVecAvx
  | 18 => ruleChunkVecF64 | 19 => ruleChunkVecAvx2Bit | 20 => ruleChunkVecAvx2Pd
  | 21 => ruleChunkVecEvex
  | _ => []

public theorem mem_allRuleEntries_of_mem_rulesForChunk {ci : Nat} (hci : ci < 22)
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
  | 18, h => exact hmemChunk ruleChunkVecF64 (by simp [ruleChunksList]) h
  | 19, h => exact hmemChunk ruleChunkVecAvx2Bit (by simp [ruleChunksList]) h
  | 20, h => exact hmemChunk ruleChunkVecAvx2Pd (by simp [ruleChunksList]) h
  | 21, h => exact hmemChunk ruleChunkVecEvex (by simp [ruleChunksList]) h
  | _ + 22, _ => exact absurd hci (by omega)

public theorem chunkCovAll : ∀ (ci : Nat) (hci : ci < 22),
    checkChunkCovered ci (xedSubsetRawChunks[ci]'(by show ci < 22; exact hci))
      (rulesForChunk ci) = true
  | 0, _ => chunkCov0 | 1, _ => chunkCov1 | 2, _ => chunkCov2 | 3, _ => chunkCov3
  | 4, _ => chunkCov4 | 5, _ => chunkCov5 | 6, _ => chunkCov6 | 7, _ => chunkCov7
  | 8, _ => chunkCov8 | 9, _ => chunkCov9 | 10, _ => chunkCov10 | 11, _ => chunkCov11
  | 12, _ => chunkCov12 | 13, _ => chunkCov13 | 14, _ => chunkCov14 | 15, _ => chunkCov15
  | 16, _ => chunkCov16 | 17, _ => chunkCov17 | 18, _ => chunkCov18
  | 19, _ => chunkCov19 | 20, _ => chunkCov20 | 21, _ => chunkCov21
  | _ + 22, h => absurd h (by omega)

public theorem chunkDisjAll (e₁ e₂ : XedRuleEntry)
    (he₁ : e₁ ∈ allRuleEntries) (he₂ : e₂ ∈ allRuleEntries) :
    entryIdEq e₁ e₂ = true ∨ descsCompat e₁.desc e₂.desc = false :=
  allRuleEntries_pair_ok e₁ e₂ he₁ he₂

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
      dsimp only [opcodesCompat]
      dsimp only [srmOk, List.length_nil] at hs1 hs2
      rw [Nat.add_zero] at hs1 hs2
      cases hr : readByteAt? bytes off₀ with
      | none => rw [hr] at hs1; cases hs1
      | some b =>
        rw [hr] at hs1 hs2; dsimp only at hs1 hs2
        have h1 := of_decide_eq_true hs1; have h2 := of_decide_eq_true hs2
        exact decide_eq_true (by omega)
  | off₀, [], b2 :: r2, srm1, _, _, hs1, hm2, _ => by
    cases srm1 with
    | none => rfl
    | some b1 =>
      dsimp only [srmOk, List.length_nil] at hs1; rw [Nat.add_zero] at hs1
      dsimp only [bytesMatchOpcodes] at hm2
      cases hr : readByteAt? bytes off₀ with
      | none => rw [hr] at hs1; cases hs1
      | some b =>
        rw [hr] at hs1 hm2; dsimp only at hs1 hm2
        obtain ⟨hb2, _⟩ := Bool.and_eq_true _ _ |>.mp hm2
        rw [beq_iff_eq.mp hb2]; dsimp only [opcodesCompat]; exact hs1
  | off₀, b1 :: r1, [], _, srm2, hm1, _, _, hs2 => by
    cases srm2 with
    | none => rfl
    | some b2 =>
      dsimp only [srmOk, List.length_nil] at hs2; rw [Nat.add_zero] at hs2
      dsimp only [bytesMatchOpcodes] at hm1
      cases hr : readByteAt? bytes off₀ with
      | none => rw [hr] at hs2; cases hs2
      | some b =>
        rw [hr] at hm1 hs2; dsimp only at hm1 hs2
        obtain ⟨hb1, _⟩ := Bool.and_eq_true _ _ |>.mp hm1
        rw [beq_iff_eq.mp hb1]; dsimp only [opcodesCompat]; exact hs2
  | off₀, b1 :: r1, b2 :: r2, srm1, srm2, hm1, hs1, hm2, hs2 => by
    dsimp only [bytesMatchOpcodes] at hm1 hm2
    cases hr : readByteAt? bytes off₀ with
    | none => rw [hr] at hm1; cases hm1
    | some b =>
      rw [hr] at hm1 hm2; dsimp only at hm1 hm2
      obtain ⟨h1a, h1b⟩ := Bool.and_eq_true _ _ |>.mp hm1
      obtain ⟨h2a, h2b⟩ := Bool.and_eq_true _ _ |>.mp hm2
      have hbeq : b1 = b2 := (beq_iff_eq.mp h1a).trans (beq_iff_eq.mp h2a).symm; subst hbeq
      dsimp only [opcodesCompat]
      rw [beq_self_eq_true, Bool.true_and]
      exact opcodesCompat_of_matches bytes (off₀ + 1) r1 r2 srm1 srm2 h1b
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm r1.length 1] using hs1)
        h2b
        (by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm r2.length 1] using hs2)

private theorem optCompat_of_all_eq {α : Type} [BEq α] [LawfulBEq α]
    {o1 o2 : Option α} {x : α}
    (h1 : o1.all (· == x) = true) (h2 : o2.all (· == x) = true) :
    optCompat o1 o2 = true := by
  cases o1 <;> cases o2 <;> first | rfl | (dsimp only [optCompat]; simp_all)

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

private theorem descMatchesPrefix_elim {d : XedFormDesc} {sp : XedSpace} {mp : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray} {off₀ : Nat}
    (h : descMatchesPrefix d sp mp env₁ bytes off₀ = true) :
    (descSpace d == sp) = true ∧ (d.mapNo == mp) = true ∧
    d.key.req66?.all (· == (env₁.get "OSZ" == 1)) = true ∧
    (!d.key.reqF3 || env₁.get "REP" == 3) = true ∧
    (if iclassRequiresRep0 d.key.iclass then env₁.get "REP" == 0 else true) = true ∧
    d.key.reqRexW?.all (· == (env₁.get "REXW" == 1)) = true ∧
    (if d.key.isVex || rolesUseZmm d.roles then d.key.vexPp == env₁.get "VEX_PREFIX" else true) =
      true ∧
    (if rolesUseZmm d.roles then env₁.get "VL" == 2
     else if d.key.isVex && !isVexLigIclass d.key.iclass then
      env₁.get "VL" == (if rolesUseYmm d.roles then 1 else 0) else true) = true ∧
    (if d.reqNovsr then env₁.get "VEXDEST3" == 1 && env₁.get "VEXDEST210" == 7 else true) = true ∧
    bytesMatchOpcodes bytes off₀ d.key.opcodes = true ∧
    srmOk bytes (off₀ + d.key.opcodes.length) d.key.srmBase? = true ∧
    (match d.key.modIs3?, d.key.regFixed? with
     | none, none => true
     | m?, r? =>
       match readByteAt? bytes (off₀ + d.key.opcodes.length) with
       | some b => m?.all (· == (b.toNat / 64 == 3)) && r?.all (· == ((b.toNat / 8) % 8))
       | none => false) = true := by
  dsimp only [descMatchesPrefix] at h
  obtain ⟨h, h12⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h11⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h10⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h9⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h8⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h7⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

public theorem descsCompat_of_matches {d₁ d₂ : XedFormDesc} {sp : XedSpace} {mp : Nat}
    {env₁ : FieldEnv} {bytes : ByteArray} {off₀ : Nat}
    (h1 : descMatchesPrefix d₁ sp mp env₁ bytes off₀ = true)
    (h2 : descMatchesPrefix d₂ sp mp env₁ bytes off₀ = true) :
    descsCompat d₁ d₂ = true := by
  rcases descMatchesPrefix_elim h1 with ⟨h1_sp, h1_mp, h1_66, h1_f3, h1_rep0, h1_rw, h1_vpp,
    h1_vl, _, h1_opc, h1_srm, h1_mod⟩
  rcases descMatchesPrefix_elim h2 with ⟨h2_sp, h2_mp, h2_66, h2_f3, h2_rep0, h2_rw, h2_vpp,
    h2_vl, _, h2_opc, h2_srm, h2_mod⟩
  have hsp : descSpace d₁ = descSpace d₂ :=
    (beq_iff_eq.mp h1_sp).trans (beq_iff_eq.mp h2_sp).symm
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
  have hvpp : (!(d₁.key.isVex || rolesUseZmm d₁.roles) || d₁.key.vexPp == d₂.key.vexPp) = true := by
    cases hve1 : (d₁.key.isVex || rolesUseZmm d₁.roles)
    · rfl
    · have hve2 : (d₂.key.isVex || rolesUseZmm d₂.roles) = true := by
        unfold descSpace at hsp
        cases hz1 : rolesUseZmm d₁.roles <;> cases hv1 : d₁.key.isVex <;>
          cases hz2 : rolesUseZmm d₂.roles <;> cases hv2 : d₂.key.isVex <;>
          simp [hz1, hv1, hz2, hv2] at hve1 hsp ⊢
      simp [hve1] at h1_vpp; simp [hve2] at h2_vpp; simp [h1_vpp, h2_vpp]
  have hvl : (!(d₁.key.isVex && !rolesUseZmm d₁.roles) || isVexLigIclass d₁.key.iclass ||
      isVexLigIclass d₂.key.iclass || rolesUseYmm d₁.roles == rolesUseYmm d₂.roles) = true := by
    cases hv1 : d₁.key.isVex
    · rfl
    · cases hz1 : rolesUseZmm d₁.roles
      · have ⟨hz2, hv2⟩ : rolesUseZmm d₂.roles = false ∧ d₂.key.isVex = true := by
          unfold descSpace at hsp
          cases hz2 : rolesUseZmm d₂.roles <;> cases hv2 : d₂.key.isVex <;>
            simp [hz1, hv1, hz2, hv2] at hsp ⊢
        cases hl1 : isVexLigIclass d₁.key.iclass
        · cases hl2 : isVexLigIclass d₂.key.iclass
          · simp only [hz1, hv1, hl1, Bool.false_eq_true, Bool.not_false, Bool.and_self,
              ↓reduceIte, beq_iff_eq] at h1_vl
            simp only [hz2, hv2, hl2, Bool.false_eq_true, Bool.not_false, Bool.and_self,
              ↓reduceIte, beq_iff_eq] at h2_vl
            cases hy1 : rolesUseYmm d₁.roles <;> cases hy2 : rolesUseYmm d₂.roles <;>
              simp [hy1] at h1_vl <;> simp [hy2] at h2_vl <;> first | rfl | omega
          · simp
        · simp
      · rfl
  have hopc := opcodesCompat_of_matches bytes off₀ d₁.key.opcodes d₂.key.opcodes
    d₁.key.srmBase? d₂.key.srmBase? h1_opc h1_srm h2_opc h2_srm
  have hmod : (if (d₁.key.opcodes.length == d₂.key.opcodes.length) &&
      d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone then
      optCompat d₁.key.modIs3? d₂.key.modIs3? && optCompat d₁.key.regFixed? d₂.key.regFixed?
    else true) = true := by
    by_cases hc : ((d₁.key.opcodes.length == d₂.key.opcodes.length) &&
        d₁.key.srmBase?.isNone && d₂.key.srmBase?.isNone) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have hm1' := mod_reg_all_of_match bytes (off₀ + d₁.key.opcodes.length)
        d₁.key.modIs3? d₁.key.regFixed? h1_mod
      have hm2' := mod_reg_all_of_match bytes (off₀ + d₁.key.opcodes.length)
        d₂.key.modIs3? d₂.key.regFixed? (hc.1.1 ▸ h2_mod)
      rw [optCompat_of_all_eq hm1'.1 hm2'.1, optCompat_of_all_eq hm1'.2 hm2'.2]; rfl
    · rw [ite_eq_right hc]
  dsimp only [descsCompat]
  rw [hvpp, hvl, hsp, hmp, beq_self_eq_true, beq_self_eq_true,
    optCompat_of_all_eq h1_66 h2_66, hf3,
    optCompat_of_all_eq h1_rw h2_rw, hopc, hmod]; rfl

/-! ## 4. No-Bare-Relative-Label Predicates -/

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
  | .movbe d s | .movsx d s | .movzx d s => noBareRelLabelRm d && noBareRelLabelRm s
  | .push s => noBareRelLabelOpd s
  | .pop d | .setcc _ d | .not d | .neg d | .mul d | .imul1 d | .div d | .idiv d
  | .inc d | .dec d | .rol d _ | .ror d _ | .shl d _ | .shr d _ | .sar d _
  | .shld d _ _ | .shrd d _ _ | .rcl d _ | .rcr d _ => noBareRelLabelRm d
  | .cmovcc _ _ s | .adcx _ s | .adox _ s | .popcnt _ s | .tzcnt _ s | .lzcnt _ s
  | .bsf _ s | .bsr _ s | .xchg s _ | .shlx _ s _ | .shrx _ s _ | .sarx _ s _ | .rorx _ s _
  | .mulx _ _ s | .andn _ _ s | .bextr _ s _ | .blsi _ s | .blsmsk _ s | .blsr _ s
  | .bzhi _ s _ | .pdep _ _ s | .pext _ _ s =>
    noBareRelLabelRm s
  | .lea _ a => noBareRelLabelAddr a
  | .add d s | .adc d s | .sub d s | .sbb d s | .cmp d s | .test d s | .and d s
  | .or d s | .xor d s | .bt d s | .bts d s | .btr d s | .btc d s =>
    noBareRelLabelRm d && noBareRelLabelOpd s
  | .imul dst s1 s2 =>
    (match dst with | some d => noBareRelLabelRm d | none => true) &&
    noBareRelLabelRm s1 && noBareRelLabelOpd s2
  | .jmp t | .call t =>
    match t with
    | .rel c => noBareRelLabelConst c
    | .mem a => noBareRelLabelAddr a
    | .reg _ => true
  | .bswap _ | .cld | .std | .cbw | .cwd | .movs _ | .stos _ | .ret
  | .jcc _ _ | .jrcxz _ | .loop _ _ | .nop | .prefetch _ _ => true

@[expose] public def noBareRelLabelAvxRm {w : AvxWidth} : AvxRegOrMem w → Bool
  | .avx _ => true
  | .mem a => noBareRelLabelAddr a

/-- True iff `ins` has no bare `.label _` in `.jmp (.rel _)`, `.call (.rel _)`, or RIP-relative
memory operands, and is not an MXCSR-unsafe SSE FP arithmetic instruction (`addps`/`subps`). -/
@[expose] public def noBareRelLabelInstr : Kraken.X64.Instr → Bool
  | .regular _ _ op => noBareRelLabelOp op
  | .avx _ _ op =>
    match op with
    | .addps _ _ | .subps _ _ => false
    | .movups d s | .movaps d s | .movdqu d s | .movdqa d s
    | .padd _ d s | .pcmpeq _ d s | .pshufb d s | .pand d s | .pandn d s | .por d s | .pxor d s
    | .punpckl _ d s | .punpckh _ d s | .sha256rnds2 d s | .sha256msg1 d s | .sha256msg2 d s
    | .pshufd d s _ | .palignr d s _ | .pblendw d s _ | .pclmulqdq d s _
    | .vmovups d s | .vmovdqu d s =>
      noBareRelLabelAvxRm d && noBareRelLabelAvxRm s
    | .psll _ d sc | .psrl _ d sc =>
      noBareRelLabelAvxRm d &&
        match sc with | .regOrMem rm => noBareRelLabelAvxRm rm | .imm8 _ => true
    | .vpsll _ d s sc | .vpsrl _ d s sc =>
      noBareRelLabelAvxRm d && noBareRelLabelAvxRm s &&
        match sc with | .regOrMem rm => noBareRelLabelAvxRm rm | .imm8 _ => true
    | .vpadd _ d s1 s2 | .vpcmpeq _ d s1 s2 | .vperm _ d s1 s2
    | .vpand d s1 s2 | .vpandn d s1 s2 | .vpor d s1 s2 | .vpxor d s1 s2
    | .vpunpckl _ d s1 s2 | .vpunpckh _ d s1 s2 | .vperm2i128 d s1 s2 _
    | .vpclmulqdq d s1 s2 _ =>
      noBareRelLabelAvxRm d && noBareRelLabelAvxRm s1 && noBareRelLabelAvxRm s2
    | .movToAvx _ _ s | .vmovIn _ _ s => noBareRelLabelRm s
    | .movFromAvx _ d _ | .vmovOut _ d _ => noBareRelLabelRm d
    | .vaddsd _ _ s | .vsubsd _ _ s | .vmulsd _ _ s | .vdivsd _ _ s | .vsqrtsd _ _ s
    | .vfmadd231sd _ _ s | .vucomisd _ s | .vcvttsd2si _ _ s => noBareRelLabelAvxRm s
    | .vcvtsi2sd _ _ _ s => noBareRelLabelRm s
    | .vaddpd _ _ s | .vsubpd _ _ s | .vmulpd _ _ s | .vfmadd231pd _ _ s
    | .vunpcklpd _ _ s | .vunpckhpd _ _ s => noBareRelLabelAvxRm s
    | .vbroadcastsd _ s | .vcvtps2pd _ s | .vinsertf128 _ _ s _
    | .vextractf128 s _ _ => noBareRelLabelAvxRm s
    | .vmovdqu32 d s | .vmovupd d s => noBareRelLabelAvxRm d && noBareRelLabelAvxRm s
    | .vpandq _ _ s | .vpxorq _ _ s
    | .vinsertf64x4 _ _ s _ | .vextractf64x4 s _ _ => noBareRelLabelAvxRm s
    | .vpternlog _ _ _ s3 _ => noBareRelLabelAvxRm s3
    | .vmovdqa32 _ _ | .vpror _ _ _ _ | .vmovq _ _ | .vzeroupper
    | .vmovaps _ _ | .vmovdqa _ _ | .vpshufb _ _ _ | .vshufps _ _ _ _
    | .vpermi2 _ _ _ _ | .vinserti64x4 _ _ _ _ => true

/-- True iff no instruction in `prog` uses bare `.label _` in `.jmp`/`.call`/RIP-relative ops. -/
@[expose] public def noBareRelLabelProg (prog : Kraken.X64.Program) : Bool :=
  prog.all fun
    | .instr ins => noBareRelLabelInstr ins
    | _ => true

public theorem noBareRelLabelProg_append (a b : Kraken.X64.Program) :
    noBareRelLabelProg (a ++ b) = (noBareRelLabelProg a && noBareRelLabelProg b) :=
  List.all_append

/-- `noBareRelLabelProg` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem noBareRelLabelProg_flatten :
    ∀ {chunks : List Kraken.X64.Program},
      (∀ ds ∈ chunks, noBareRelLabelProg ds = true) →
      noBareRelLabelProg chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, noBareRelLabelProg_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      noBareRelLabelProg_flatten fun c hc => h c (List.mem_cons_of_mem _ hc)⟩

public theorem noBareRelLabelInstr_of_mem {prog : Kraken.X64.Program} {ins : Kraken.X64.Instr}
    (hprog : noBareRelLabelProg prog = true) (hmem : Kraken.Directive.instr ins ∈ prog) :
    noBareRelLabelInstr ins = true :=
  (List.all_eq_true.mp hprog) (.instr ins) hmem

public theorem noBareRelLabelInstr_of_getElem? {prog : Kraken.X64.Program} {i : Nat}
    {ins : Kraken.X64.Instr} (hprog : noBareRelLabelProg prog = true)
    (hi : prog[i]? = some (.instr ins)) :
    noBareRelLabelInstr ins = true :=
  noBareRelLabelInstr_of_mem hprog (List.mem_of_getElem? hi)

end LeanQbe.T.Amd64.Native
