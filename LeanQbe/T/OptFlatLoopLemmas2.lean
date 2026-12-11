module

public import LeanQbe.T.OptFlatLoop
public import LeanQbe.T.OptFlatLoopLemmas0
public import LeanQbe.T.FlatDirectLemmas
public import LeanQbe.T.PassFlatKit
public import LeanQbe.T.OptFlatSimKit
public import LeanQbe.T.LoopRotateLemmas

/-! # Header Peel/Emit & `.groupRotJoin` Equivalence Lemmas for `OptFlatLoop`
Shared helper lemmas (`flatExprFlat_both`, `validateHdrFlat_*`, `hdrPeelFlat_of_validateHdr`,
`hdrEmitFlat_eq`, `ValEx`, `valEx_groupRot*`, and `groupRotJoinFlat_eq`) extracted from
`OptFlatLoopLemmas` so both files and all declarations remain small and fast to verify. -/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatLoop

open OptFlatPlanKit
open OptFlatSimKit
open LoopRotate

/-! ## 1. `RotLFlatMatch`, `flatExprFlat`, and `validateHdrFlat` helpers -/

@[expose] public def RotLFlatMatch {rs : List Ty} :
    (ts : List Ty) → RotLFlat rs ts → RotL K KL rs ts → Prop
  | _, .keep l₁, .keep l₂ => l₁ = l₂
  | _, .expand f₁, .expand f₂ =>
    ∀ (od ld : Nat) (args : Tup (Arg K) _),
      f₁ od ld args = toTFlat (f₂ args) od ld
  | _, .expandOrKeep f₁ l₁, .expandOrKeep f₂ l₂ =>
    l₁ = l₂ ∧
    ∀ (od ld : Nat) (args : Tup (Arg K) _),
      f₁ od ld args = toTFlat (f₂ args) od ld
  | _, .dead, .dead => True
  | _, _, _ => False

public theorem wrapKeepLabelsFlat_rel {rs : List Ty} :
    {sig : List (List Ty)} → (ls : Tup KL sig) →
    TRel (RotLFlatMatch (rs := rs)) (wrapKeepLabelsFlat ls) (wrapKeepLabels ls)
  | [], () => TRel.nil
  | _ :: _, (_, ls) => TRel.cons rfl (wrapKeepLabelsFlat_rel ls)

public theorem flatExprFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      toTFlat (flatExpr (denote (OptArg K) (RotL K KL rs) tf vs ls)) outVD outLD =
        flatExprFlat tf inVD inVE inLD inLE outVD outLD) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inVD outVD inLD outLD inVE inLE} (_ : Unit),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inVD inVE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      toTBlocks (flatExpr.flatBlocks (denoteB (OptArg K) (RotL K KL rs) tb vs ls)) outVD outLD =
        flatBlocksFlat tb inVD inVE inLD inLE outVD outLD) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls) ⟨
    @fun ts _ _ _ _ _ outVD _ _ _ _ _ op k hΓ _ hm hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha
      dsimp only [denote, flatExprFlat]; rw [hargs]; dsimp only [flatExpr, flatOptOp, toTFlat]
      exact congrArg (TFlat.let_ _)
        (ih () (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels ts outVD))) hlr hk),
    @fun _ _ _ _ _ outVD _ _ _ _ _ sym k hΓ _ hm hlr hwf ih => by
      have hk := wf_roAddr hwf
      dsimp only [denote, flatExprFlat, flatExpr, toTFlat]
      exact congrArg (TFlat.roAddr sym)
        (ih () (.cons hΓ) (hm.cons i64 (some (.var outVD))) hlr hk),
    @fun _ _ _ _ _ outVD _ _ _ _ _ t a k hΓ _ hm hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      have ha' := denoteArg_eq_some_resolveEnvArg hΓ hm a ha
      dsimp only [denote, flatExprFlat]; rw [ha']; dsimp only [flatExpr, toTFlat]
      exact congrArg (TFlat.load t _) (ih () (.cons hΓ) (hm.cons t (some (.var outVD))) hlr hk),
    fun _ v a k hΓ _ hm hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      have hv' := denoteArg_eq_some_resolveEnvArg hΓ hm v hv
      have ha' := denoteArg_eq_some_resolveEnvArg hΓ hm a ha
      dsimp only [denote, flatExprFlat]; rw [hv', ha']; dsimp only [flatExpr, toTFlat]
      exact congrArg (TFlat.store _ _) (ih () hΓ hm hlr hk),
    @fun _ _ _ _ _ _ outVD _ _ _ _ hint _ f bs args k hΓ _ hm hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha
      dsimp only [denote, flatExprFlat]; rw [hargs]; dsimp only [flatExpr, toTFlat]
      exact congrArg (TFlat.call f bs _ · hint)
        (ih () (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels bs outVD))) hlr hk),
    @fun _ _ _ _ _ _ outVD _ _ _ _ _ tbl bs idx args k hΓ _ hm hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      have hidx := denoteArg_eq_some_resolveEnvArg hΓ hm idx hi
      have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha
      dsimp only [denote, flatExprFlat]; rw [hidx, hargs]; dsimp only [flatExpr, toTFlat]
      exact congrArg (TFlat.callTable tbl bs _ _)
        (ih () (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels bs outVD))) hlr hk),
    @fun _ _ _ _ _ outVD _ _ _ _ _ size align ts body k hΓ _ hm hlr hwf ihb ihk => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote, flatExprFlat, flatExpr, toTFlat]
      have hlrB : CtxTypes [ts] ([⟨ts, (RotL.keep 0 : RotL K KL rs ts)⟩] :
            List ((ts : List Ty) × RotL K KL rs ts)) ∧
          TrieRelMatch (f₁ := RotLFlat rs) (f₂ := RotL K KL rs) (RotLFlatMatch (rs := rs)) 1
            (Trie.empty.insert 0 ⟨ts, (RotLFlat.keep 0 : RotLFlat rs ts)⟩)
            ([⟨ts, (RotL.keep 0 : RotL K KL rs ts)⟩] : List ((ts : List Ty) × RotL K KL rs ts)) :=
        ⟨.cons .nil,
          (TrieRelMatch.empty (R := RotLFlatMatch (rs := rs))).cons
            (show RotLFlatMatch ts (RotLFlat.keep 0) (RotL.keep 0) from rfl)⟩
      rw [ihb (outVD' := outVD + 1) (outLD' := 1) () (.cons hΓ) (.cons .nil)
          (hm.cons i64 (some (.var outVD))) hlrB hb,
        ihk () (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels ts outVD))) hlr hk],
    fun _ c t e hΓ _ hm _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      have hca := denoteArg_eq_some_resolveEnvArg hΓ hm c hc
      dsimp only [denote, flatExprFlat]; rw [hca]; dsimp only [flatExpr, toTFlat]
      exact congr (congrArg (TFlat.jnz _) (iht () ht)) (ihe () he),
    @fun _ _ _ _ _ _ outVD _ outLD _ _ _ j args hΓ _ hm hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w₁, w₂, hres, hlk, hmrel⟩ := hlr.2.resolveLabel_rel hlr.1 hj
      have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm args ha
      dsimp only [denote, flatExprFlat]; rw [hlk, hargs, hres]
      cases w₁ <;> cases w₂ <;> dsimp only [RotLFlatMatch] at hmrel <;> try contradiction
      · subst hmrel; rfl
      · exact (hmrel outVD outLD _).symm
      · exact (hmrel.2 outVD outLD _).symm
      · rfl,
    fun _ vs' hΓ _ hm _ hwf => by
      have hvs := denoteArgs_eq_some_resolveEnvArgs hΓ hm vs' hwf
      dsimp only [denote, flatExprFlat]; rw [hvs]; rfl,
    fun _ _ args hΓ _ hm _ hwf => by
      have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm args hwf
      dsimp only [denote, flatExprFlat]; rw [hargs]; rfl,
    fun _ _ _ _ _ _ => rfl,
    @fun sig _ Δ _ ls _ outVD _ outLD _ _ _ bodies k _ hΔ _ hlr hwf ihB ihK => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      dsimp only [denote, flatExprFlat, flatExpr, toTFlat]
      have hlr' : CtxTypes (pushTypes sig Δ) (pushTup (wrapKeepLabels (Tup.levels sig outLD)) ls) ∧
          TrieRelMatch (RotLFlatMatch (rs := rs)) (_ + sig.length)
            (insertTupEnv _ _ (wrapKeepLabelsFlat (Tup.levels sig outLD)))
            (pushTup (wrapKeepLabels (Tup.levels sig outLD)) ls) :=
        ⟨ctxTypes_pushTup_rev _ hΔ, hlr.2.pushTup (wrapKeepLabelsFlat_rel (Tup.levels sig outLD))⟩
      rw [ihB (outLD' := outLD + sig.length) () (ctxTypes_pushTup_rev _ hΔ) hlr' hb,
        ihK (outLD' := outLD + sig.length) () (ctxTypes_pushTup_rev _ hΔ) hlr' hk],
    fun _ _ _ _ _ _ => rfl,
    @fun ts _ _ _ _ _ _ outVD _ outLD _ _ _ b bs hΓ _ hm hlr hwf ihb ihbs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      dsimp only [denoteB, flatBlocksFlat, flatExpr.flatBlocks, toTBlocks]
      exact congr (congrArg TBlocks.cons
        (ihb (outVD' := outVD + ts.length) (outLD' := outLD) () (CtxTypes.push _ hΓ)
          (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels ts outVD))) hlr hb))
        (ihbs () hbs)⟩

private theorem hdr_inj_eq {rs : List Ty} {sh2 sh : Trie Unit} {tF2 eF2 tF eF : TFlat rs}
    {nv2 nv' : Nat} (h : some (sh2, tF2, eF2, nv2) = some (sh, tF, eF, nv')) :
    tF2 = tF ∧ eF2 = eF ∧ nv2 = nv' := by
  injection h with h0
  exact ⟨congrArg (·.2.1) h0, congrArg (·.2.2.1) h0, congrArg (·.2.2.2) h0⟩

public theorem validateHdrFlat_let_some {rs dts dts' : List Ty} {ss : HdrPlan}
    {op : Op K dts'} {k : TFlat rs} {nv inLD : Nat}
    {inLE : Trie ((ts : List Ty) × BoolL ts)} {sh : Trie Unit} {tF eF : TFlat rs} {nv' : Nat}
    (hvh : validateHdrFlat (.let_ dts :: ss) (.let_ op k) nv inLD inLE =
      some (sh, tF, eF, nv')) :
    ∃ (heq : dts = dts') (sh2 : Trie Unit),
      isSafeHdrOp op.code = true ∧
      validateHdrFlat ss k (nv + dts.length) inLD inLE = some (sh2, tF, eF, nv') ∧
      (tysDecEq dts dts' = isTrue heq) := by
  dsimp only [validateHdrFlat] at hvh
  cases hdec : tysDecEq dts dts' with
  | isFalse _ => rw [hdec] at hvh; contradiction
  | isTrue heq =>
    subst heq; rw [hdec] at hvh; dsimp only at hvh
    cases hsafe : isSafeHdrOp op.code with
    | false => rw [hsafe] at hvh; contradiction
    | true =>
      simp only [hsafe, ↓reduceIte] at hvh
      cases hvh2 : validateHdrFlat ss k (nv + dts.length) inLD inLE with
      | none => rw [hvh2] at hvh; contradiction
      | some val =>
        rcases val with ⟨sh2, tF2, eF2, nv2⟩; rw [hvh2] at hvh
        rcases hdr_inj_eq hvh with ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, sh2, rfl, rfl, rfl⟩

public theorem validateHdrFlat_load_some {rs : List Ty} {t t' : Ty} {ss : HdrPlan}
    {a : Arg K i64} {k : TFlat rs} {nv inLD : Nat}
    {inLE : Trie ((ts : List Ty) × BoolL ts)} {sh : Trie Unit} {tF eF : TFlat rs} {nv' : Nat}
    (hvh : validateHdrFlat (.load t :: ss) (.load t' a k) nv inLD inLE =
      some (sh, tF, eF, nv')) :
    ∃ (heq : t = t') (sh2 : Trie Unit),
      validateHdrFlat ss k (nv + 1) inLD inLE = some (sh2, tF, eF, nv') ∧
      (tyDecEq t t' = isTrue heq) := by
  dsimp only [validateHdrFlat] at hvh
  cases hdec : tyDecEq t t' with
  | isFalse _ => rw [hdec] at hvh; contradiction
  | isTrue heq =>
    subst heq; rw [hdec] at hvh; dsimp only at hvh
    cases hvh2 : validateHdrFlat ss k (nv + 1) inLD inLE with
    | none => rw [hvh2] at hvh; contradiction
    | some val =>
      rcases val with ⟨sh2, tF2, eF2, nv2⟩; rw [hvh2] at hvh
      rcases hdr_inj_eq hvh with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, sh2, rfl, rfl⟩

public theorem validateHdrFlat_test_some {rs : List Ty} {tdir : Bool} {ss : HdrPlan}
    {c : Arg K .bool} {t e : TFlat rs} {nv inLD : Nat}
    {inLE : Trie ((ts : List Ty) × BoolL ts)} {sh : Trie Unit} {tF eF : TFlat rs} {nv' : Nat}
    (hvh : validateHdrFlat (.test tdir :: ss) (.jnz c t e) nv inLD inLE =
      some (sh, tF, eF, nv')) :
    ∃ sh2 : Trie Unit,
      validateHdrFlat ss (if tdir then t else e) nv inLD inLE = some (sh2, tF, eF, nv') := by
  dsimp only [validateHdrFlat] at hvh
  cases hsx : validateLeafFlat (if tdir then e else t) nv inLD inLE with
  | none => rw [hsx] at hvh; contradiction
  | some _ =>
    rw [hsx] at hvh
    cases hvh2 : validateHdrFlat ss (if tdir then t else e) nv inLD inLE with
    | none => rw [hvh2] at hvh; contradiction
    | some val =>
      rcases val with ⟨sh2, tF2, eF2, nv2⟩; rw [hvh2] at hvh
      rcases hdr_inj_eq hvh with ⟨rfl, rfl, rfl⟩
      exact ⟨sh2, rfl⟩

/-! ## 2. Header Peel & Emit Equivalence (`hdrPeelFlat`, `hdrEmitFlat`) -/

public theorem hdrPeelFlat_of_validateHdr {rs tail : List Ty} (dir wantCont : Bool) :
    (hdr : HdrPlan) → (ms : List (List Bool)) →
    (params : Tup K (stepMasksSig hdr ms tail)) →
    (b : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × OptArg K t)} →
    {nv inVD inLD_v : Nat} → {inLE_v : Trie ((ts : List Ty) × BoolL ts)} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {sh : Trie Unit} → {tF eF : TFlat rs} → {nv' : Nat} →
    validateHdrFlat hdr b nv inLD_v inLE_v = some (sh, tF, eF, nv') →
    CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → b.wfCheck Γ Δ = true →
    ∃ (iv' : Nat) (ie' : Trie ((t : Ty) × OptArg K t)) (Γ' : List Ty)
      (vs' : List ((t : Ty) × OptArg K t)),
      iv' = inVD + hdrStepCount hdr ∧
      hdrPeelFlat dir wantCont hdr ms params b inVD inVE =
        some (if wantCont == dir then tF else eF, iv', ie') ∧
      CtxTypes Γ' vs' ∧ TrieCtxMatch iv' ie' vs' ∧
      (if wantCont == dir then tF else eF).wfCheck Γ' Δ = true ∧
      (∀ (ls : List ((ts : List Ty) × RotL K KL rs ts)), CtxTypes Δ ls →
        hdrPeel dir wantCont hdr ms params (denote (OptArg K) (RotL K KL rs) b vs ls) =
          denote (OptArg K) (RotL K KL rs) (if wantCont == dir then tF else eF) vs' ls)
  | [], _, _, b, Γ, _, vs, _, inVD, _, _, inVE, _, _, _, _, hvh, hΓ, hm, hwf => by
    cases b with
    | jnz c _ _ =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [validateHdrFlat] at hvh; cases hvh
      refine ⟨inVD, inVE, Γ, vs, rfl, rfl, hΓ, hm,
        (by cases wantCont == dir <;> first | exact ht | exact he), ?_⟩
      intro ls _
      have hca := denoteArg_eq_some_resolveEnvArg hΓ hm c hc
      dsimp only [denote]; rw [hca]; dsimp only [hdrPeel]; cases wantCont == dir <;> rfl
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction
  | .let_ dts :: ss, ms, params, b, Γ, Δ, vs, nv, inVD, inLD_v, inLE_v, inVE, _, tF, eF, nv',
      hvh, hΓ, hm, hwf => by
    cases b with
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf
      obtain ⟨heq, _, _, hvh2, hdec⟩ := validateHdrFlat_let_some hvh
      subst heq
      let hsp := LoopRotate.tupSplit (filterTys dts (ms.headD [])) params
      obtain ⟨iv', ie', Γ', vs', hiv', hpeel, hΓ', hm', hwf', hden⟩ :=
        hdrPeelFlat_of_validateHdr dir wantCont ss ms.tail hsp.2 k
          (Γ := pushTypes dts Γ) (Δ := Δ)
          (vs := pushTup (tupWiden dts (ms.headD []) hsp.1) vs)
          (nv := nv + dts.length) (inVD := inVD + dts.length)
          (inLD_v := inLD_v) (inLE_v := inLE_v)
          (inVE := insertTupEnv inVD inVE (tupWiden dts (ms.headD []) hsp.1))
          hvh2 (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
      refine ⟨iv', ie', Γ', vs', ?_, ?_, hΓ', hm', hwf', ?_⟩
      · dsimp only [hdrStepCount, HdrStep.tys] at hiv' ⊢; omega
      · dsimp only [hdrPeelFlat]; rw [hdec]; exact hpeel
      · intro ls hΔ
        have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha
        dsimp only [denote]; rw [hargs]; dsimp only [hdrPeel]; rw [hdec]; dsimp only
        exact hden ls hΔ
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction
  | .load t :: ss, ms, params, b, Γ, Δ, vs, nv, inVD, inLD_v, inLE_v, inVE, _, tF, eF, nv',
      hvh, hΓ, hm, hwf => by
    cases b with
    | load t' a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf
      obtain ⟨heq, _, hvh2, hdec⟩ := validateHdrFlat_load_some hvh
      subst heq
      let hsp := LoopRotate.tupSplit (filterTys [t] (ms.headD [])) params
      let y1 : OptArg K t := (tupWiden [t] (ms.headD []) hsp.1).1
      obtain ⟨iv', ie', Γ', vs', hiv', hpeel, hΓ', hm', hwf', hden⟩ :=
        hdrPeelFlat_of_validateHdr dir wantCont ss ms.tail hsp.2 k
          (Γ := t :: Γ) (Δ := Δ) (vs := ⟨t, y1⟩ :: vs)
          (nv := nv + 1) (inVD := inVD + 1) (inLD_v := inLD_v) (inLE_v := inLE_v)
          (inVE := inVE.insert inVD ⟨t, y1⟩)
          hvh2 (.cons hΓ) (hm.cons t y1) hk
      refine ⟨iv', ie', Γ', vs', ?_, ?_, hΓ', hm', hwf', ?_⟩
      · dsimp only [hdrStepCount, HdrStep.tys, List.length] at hiv' ⊢; omega
      · dsimp only [hdrPeelFlat]; rw [hdec]; exact hpeel
      · intro ls hΔ
        have ha' := denoteArg_eq_some_resolveEnvArg hΓ hm a ha
        dsimp only [denote]; rw [ha']; dsimp only [hdrPeel]; rw [hdec]; dsimp only
        exact hden ls hΔ
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction
  | .test tdir :: ss, ms, params, b, Γ, Δ, vs, nv, inVD, inLD_v, inLE_v, inVE, _, tF, eF, nv',
      hvh, hΓ, hm, hwf => by
    cases b with
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      obtain ⟨_, hvh2⟩ := validateHdrFlat_test_some hvh
      have hrec : (if tdir then t else e).wfCheck Γ Δ = true := by
        cases tdir <;> first | exact ht | exact he
      obtain ⟨iv', ie', Γ', vs', hiv', hpeel, hΓ', hm', hwf', hden⟩ :=
        hdrPeelFlat_of_validateHdr dir wantCont ss ms.tail params (if tdir then t else e)
          (Γ := Γ) (Δ := Δ) (vs := vs)
          (nv := nv) (inVD := inVD) (inLD_v := inLD_v) (inLE_v := inLE_v) (inVE := inVE)
          hvh2 hΓ hm hrec
      refine ⟨iv', ie', Γ', vs', ?_, ?_, hΓ', hm', hwf', ?_⟩
      · dsimp only [hdrStepCount, HdrStep.tys, List.length] at hiv' ⊢; omega
      · dsimp only [hdrPeelFlat]; exact hpeel
      · intro ls hΔ
        have hca := denoteArg_eq_some_resolveEnvArg hΓ hm c hc
        dsimp only [denote]; rw [hca]; dsimp only [hdrPeel]
        cases tdir <;> exact hden ls hΔ
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction

public theorem hdrEmitFlat_eq {rs tailC tailX : List Ty} (dir : Bool)
    (tailCArgs : Tup (Arg K) tailC) (tailXArgs : Tup (Arg K) tailX) :
    (hdr : HdrPlan) → (cMs xMs : List (List Bool)) →
    (b : TFlat rs) → {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × OptArg K t)} → {ls : List ((ts : List Ty) × RotL K KL rs ts)} →
    {inVD inLD outVD outLD nv inLD_v : Nat} →
    {inVE : Trie ((t : Ty) × OptArg K t)} →
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)} →
    {inLE_v : Trie ((ts : List Ty) × BoolL ts)} →
    {sh : Trie Unit} → {tF eF : TFlat rs} → {nv' : Nat} →
    validateHdrFlat hdr b nv inLD_v inLE_v = some (sh, tF, eF, nv') →
    CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
    TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → b.wfCheck Γ Δ = true →
    (kC : Tup (Arg K) (stepMasksSig hdr cMs tailC) → Expr K KL rs) →
    (kCFlat : Nat → Tup (Arg K) (stepMasksSig hdr cMs tailC) → TFlat rs) →
    (∀ (od : Nat) (cargs : Tup (Arg K) (stepMasksSig hdr cMs tailC)),
      toTFlat (kC cargs) od outLD = kCFlat od cargs) →
    (kX : Expr (OptArg K) (RotL K KL rs) rs →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → Expr K KL rs) →
    (kXFlat : TFlat rs → Nat → Trie ((t : Ty) × OptArg K t) → Nat →
      Tup (Arg K) (stepMasksSig hdr xMs tailX) → TFlat rs) →
    (∀ (iv' : Nat) (ie' : Trie ((t : Ty) × OptArg K t)) (Γ' : List Ty)
      (vs' : List ((t : Ty) × OptArg K t)) (od : Nat)
      (xargs : Tup (Arg K) (stepMasksSig hdr xMs tailX)),
      iv' = inVD + hdrStepCount hdr →
      CtxTypes Γ' vs' → TrieCtxMatch iv' ie' vs' →
      (if dir then eF else tF).wfCheck Γ' Δ = true →
      toTFlat (kX (denote (OptArg K) (RotL K KL rs) (if dir then eF else tF) vs' ls) xargs)
        od outLD =
        kXFlat (if dir then eF else tF) iv' ie' od xargs) →
    toTFlat (hdrEmit dir tailCArgs tailXArgs hdr cMs xMs
      (denote (OptArg K) (RotL K KL rs) b vs ls) kC kX) outVD outLD =
      hdrEmitFlat dir tailCArgs tailXArgs hdr cMs xMs b inVD inVE inLD inLE outVD outLD
        kCFlat kXFlat
  | [], _, _, b, Γ, _, vs, _, inVD, _, outVD, _, _, _, inVE, _, _,
      _, _, _, _, hvh, hΓ, hm, _, _, hwf, _, _, hkC, _, _, hkX => by
    cases b with
    | jnz c _ _ =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      dsimp only [validateHdrFlat] at hvh; cases hvh
      have hca := denoteArg_eq_some_resolveEnvArg hΓ hm c hc
      dsimp only [denote, hdrEmitFlat]; rw [hca]; dsimp only [hdrEmit]
      cases dir <;> (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [toTFlat])
      · exact congr (congrArg (TFlat.jnz _) (hkX inVD inVE Γ vs outVD tailXArgs rfl hΓ hm ht))
          (hkC outVD tailCArgs)
      · exact congr (congrArg (TFlat.jnz _) (hkC outVD tailCArgs))
          (hkX inVD inVE Γ vs outVD tailXArgs rfl hΓ hm he)
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction
  | .let_ dts :: ss, cMs, xMs, b, Γ, Δ, vs, _, inVD, inLD, outVD, _, nv, _, inVE, inLE, _,
      _, tF, eF, nv', hvh, hΓ, hm, hΔ, hrl, hwf, kC, kCFlat, hkC, kX, kXFlat, hkX => by
    cases b with
    | let_ op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf
      obtain ⟨heq, _, _, hvh2, hdec⟩ := validateHdrFlat_let_some hvh
      subst heq
      have hargs := denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args ha
      dsimp only [denote, hdrEmitFlat]; rw [hargs]; dsimp only [hdrEmit]; rw [hdec]
      dsimp only [flatOptOp, toTFlat]
      let selC := tupSelectArgs dts (cMs.headD []) (toArgTup (Tup.levels dts outVD))
      let selX := tupSelectArgs dts (xMs.headD []) (toArgTup (Tup.levels dts outVD))
      exact congrArg (TFlat.let_ _) (hdrEmitFlat_eq dir tailCArgs tailXArgs ss cMs.tail xMs.tail k
        hvh2 (CtxTypes.push _ hΓ)
        (trieCtxMatch_insertTupEnv hm (someVarsToOpt (Tup.levels dts outVD))) hΔ hrl hk
        (fun rest => kC (LoopRotate.tupAppend selC rest))
        (fun od rest => kCFlat od (LoopRotate.tupAppend selC rest)) (fun od _ => hkC od _)
        (fun ex rest => kX ex (LoopRotate.tupAppend selX rest))
        (fun ex iv ie od rest => kXFlat ex iv ie od (LoopRotate.tupAppend selX rest))
        (fun iv' ie' Γ' vs' od _ hiv' hΓ' hm' hwf' => hkX iv' ie' Γ' vs' od _
          (by dsimp only [hdrStepCount, HdrStep.tys] at hiv' ⊢; omega) hΓ' hm' hwf'))
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction
  | .load t :: ss, cMs, xMs, b, Γ, Δ, vs, _, inVD, inLD, outVD, _, nv, _, inVE, inLE, _,
      _, tF, eF, nv', hvh, hΓ, hm, hΔ, hrl, hwf, kC, kCFlat, hkC, kX, kXFlat, hkX => by
    cases b with
    | load t' a k =>
      obtain ⟨ha, hk⟩ := wf_load hwf
      obtain ⟨heq, _, hvh2, hdec⟩ := validateHdrFlat_load_some hvh
      subst heq
      have ha' := denoteArg_eq_some_resolveEnvArg hΓ hm a ha
      dsimp only [denote, hdrEmitFlat]; rw [ha']; dsimp only [hdrEmit]; rw [hdec]
      dsimp only [toTFlat]
      let selC := tupSelectArgs [t] (cMs.headD []) ((.var outVD : Arg K t), ())
      let selX := tupSelectArgs [t] (xMs.headD []) ((.var outVD : Arg K t), ())
      exact congrArg (TFlat.load t _) (hdrEmitFlat_eq dir tailCArgs tailXArgs ss cMs.tail xMs.tail k
        hvh2 (.cons hΓ) (hm.cons t (some (.var outVD))) hΔ hrl hk
        (fun rest => kC (LoopRotate.tupAppend selC rest))
        (fun od rest => kCFlat od (LoopRotate.tupAppend selC rest)) (fun od _ => hkC od _)
        (fun ex rest => kX ex (LoopRotate.tupAppend selX rest))
        (fun ex iv ie od rest => kXFlat ex iv ie od (LoopRotate.tupAppend selX rest))
        (fun iv' ie' Γ' vs' od _ hiv' hΓ' hm' hwf' => hkX iv' ie' Γ' vs' od _
          (by dsimp only [hdrStepCount, HdrStep.tys, List.length] at hiv' ⊢; omega)
          hΓ' hm' hwf'))
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction
  | .test tdir :: ss, cMs, xMs, b, Γ, Δ, vs, ls, inVD, inLD, outVD, outLD, nv, _, inVE, inLE, _,
      _, tF, eF, nv', hvh, hΓ, hm, hΔ, hrl, hwf, kC, kCFlat, hkC, kX, kXFlat, hkX => by
    cases b with
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      obtain ⟨_, hvh2⟩ := validateHdrFlat_test_some hvh
      have hca := denoteArg_eq_some_resolveEnvArg hΓ hm c hc
      dsimp only [denote, hdrEmitFlat]; rw [hca]; dsimp only [hdrEmit, toTFlat]
      have hrec := hdrEmitFlat_eq dir tailCArgs tailXArgs ss cMs.tail xMs.tail
        (if tdir then t else e) hvh2 hΓ hm hΔ hrl (by cases tdir <;> assumption)
        (outVD := outVD) (outLD := outLD)
        kC kCFlat hkC kX kXFlat fun iv' ie' Γ' vs' od xargs hiv' hΓ' hm' hwf' =>
          hkX iv' ie' Γ' vs' od xargs
            (by dsimp only [hdrStepCount, HdrStep.tys, List.length] at hiv' ⊢; omega) hΓ' hm' hwf'
      have hfe := flatExprFlat_both.1 (if tdir then e else t) () hΓ hΔ hm ⟨hΔ, hrl⟩
        (by cases tdir <;> assumption) (outVD := outVD) (outLD := outLD)
      cases tdir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec hfe ⊢
      · exact congr (congrArg (TFlat.jnz _) hfe) hrec
      · exact congr (congrArg (TFlat.jnz _) hrec) hfe
    | _ => dsimp only [validateHdrFlat] at hvh; contradiction

/-! ## 3. Validator Existence Extractors & `.groupRotJoin` Flat Equivalence -/

public abbrev ValEx (allowHdr : Bool) (p : RotPlan) {rs : List Ty}
    (tf : TFlat rs) (nv inLD : Nat) : Prop :=
  ∃ inLEb, (validateRotPlanWithFlat allowHdr p tf nv inLD inLEb).isSome

public abbrev ValExB (allowHdr : Bool) (ps : List RotPlan) {rs : List Ty}
    {sig : List (List Ty)} (tb : TBlocks rs sig) (nv inLD : Nat) : Prop :=
  ∃ inLEb, (validateRotPlanWithFlat.validateKeepBFlat allowHdr ps tb nv inLD inLEb).isSome

public theorem isSome_bind {α β : Type} {x : Option α} {f : α → Option β}
    (h : (Option.bind x f).isSome) : x.isSome := by
  cases x with | none => contradiction | some _ => rfl

public theorem isSome_bind2 {α β γ : Type} {x : Option α} {y : Option β}
    {f : α → β → Option γ} (h : (Option.bind x (fun a => Option.bind y (f a))).isSome) :
    y.isSome := by
  cases hx : x with
  | none => rw [hx] at h; contradiction
  | some a =>
    rw [hx] at h; dsimp only [Option.bind] at h
    exact isSome_bind h

public theorem valEx_groupRot {rs ts : List Ty} {allowHdr dir : Bool} {hdr : HdrPlan}
    {contMasks : List (List Bool)} {exitMode : ExitMode} {contP exitP entryP : RotPlan}
    {b k : TFlat rs} {inVD inLD : Nat} {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {shF : Trie Unit} {armTF armEF : TFlat rs} {nv'F : Nat}
    (hvhF : validateHdrFlat hdr b (inVD + ts.length) (inLD + 1)
      (inLEb.insert inLD ⟨ts, false⟩) = some (shF, armTF, armEF, nv'F))
    (hval : (validateRotPlanWithFlat allowHdr
        (.groupRot dir hdr contMasks exitMode contP exitP entryP)
        (@TFlat.group rs [ts] (.cons (ts := ts) b .nil) k) inVD inLD inLEb).isSome) :
    ValEx (allowHdr || isPartialMasks hdr contMasks) contP (if dir then armTF else armEF)
        (inVD + ts.length + hdrStepCount hdr) (inLD + 1) ∧
      ValEx allowHdr exitP (if dir then armEF else armTF)
        (inVD + ts.length + hdrStepCount hdr) (inLD + 1) ∧
      ValEx allowHdr entryP k inVD (inLD + 1) := by
  dsimp only [validateRotPlanWithFlat] at hval; rw [hvhF] at hval
  dsimp only [Bind.bind, Option.bind] at hval
  cases hsc : validateRotPlanWithFlat (allowHdr || isPartialMasks hdr contMasks) contP
      (if dir then armTF else armEF) (inVD + ts.length + hdrStepCount hdr) (inLD + 1)
      (inLEb.insert inLD ⟨ts, true⟩) with
  | none => rw [hsc] at hval; contradiction
  | some _ =>
    rw [hsc] at hval; dsimp only at hval
    cases hsx : validateRotPlanWithFlat allowHdr exitP (if dir then armEF else armTF)
        (inVD + ts.length + hdrStepCount hdr) (inLD + 1) (inLEb.insert inLD ⟨ts, false⟩) with
    | none => rw [hsx] at hval; contradiction
    | some _ =>
      rw [hsx] at hval; dsimp only at hval
      refine ⟨⟨_, by rw [hsc]; rfl⟩, ⟨_, by rw [hsx]; rfl⟩, ⟨inLEb.insert inLD ⟨ts, true⟩, ?_⟩⟩
      cases hse : validateRotPlanWithFlat allowHdr entryP k inVD (inLD + 1)
          (inLEb.insert inLD ⟨ts, true⟩) with
      | none => rw [hse] at hval; contradiction
      | some _ => rfl

public theorem valEx_groupRotJoin {rs ts tsJoin : List Ty} {allowHdr dir : Bool} {hdr : HdrPlan}
    {contMasks : List (List Bool)} {exitMode : ExitMode} {joinMask : List Bool}
    {joinP contP exitP entryP : RotPlan} {b joinBody hdrBody k : TFlat rs}
    {inVD inLD : Nat} {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {sj shF : Trie Unit} {armTF armEF : TFlat rs} {nv'F : Nat}
    (has : asSingleJoinGroup b = some (tsJoin, joinBody, hdrBody))
    (hsjv : validateRotPlanWithFlat allowHdr joinP joinBody (inVD + ts.length + tsJoin.length)
      (inLD + 2) ((inLEb.insert inLD ⟨ts, false⟩).insert (inLD + 1) ⟨tsJoin, false⟩) = some sj)
    (hvhF : validateHdrFlat hdr hdrBody (inVD + ts.length) (inLD + 2)
      ((inLEb.insert inLD ⟨ts, false⟩).insert (inLD + 1) ⟨tsJoin, true⟩) =
      some (shF, armTF, armEF, nv'F))
    (hval : (validateRotPlanWithFlat allowHdr
        (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP)
        (@TFlat.group rs [ts] (.cons (ts := ts) b .nil) k) inVD inLD inLEb).isSome) :
    ValEx allowHdr joinP joinBody (inVD + ts.length + tsJoin.length) (inLD + 2) ∧
      ValEx (allowHdr || isPartialMasks hdr contMasks) contP (if dir then armTF else armEF)
        (inVD + ts.length + hdrStepCount hdr) (inLD + 2) ∧
      ValEx allowHdr exitP (if dir then armEF else armTF)
        (inVD + ts.length + hdrStepCount hdr) (inLD + 2) ∧
      ValEx allowHdr entryP k inVD (inLD + 1) := by
  dsimp only [validateRotPlanWithFlat] at hval
  rw [has] at hval; dsimp only at hval
  rw [hsjv] at hval; dsimp only [Bind.bind, Option.bind] at hval
  cases hchkJ : checkDeadMask inVD sj ts joinMask with
  | false => rw [hchkJ] at hval; contradiction
  | true =>
    rw [hchkJ] at hval; rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hval
    rw [hvhF] at hval; dsimp only [Bind.bind, Option.bind] at hval
    cases hsc : validateRotPlanWithFlat (allowHdr || isPartialMasks hdr contMasks) contP
        (if dir then armTF else armEF) (inVD + ts.length + hdrStepCount hdr) (inLD + 2)
        ((inLEb.insert inLD ⟨ts, true⟩).insert (inLD + 1) ⟨tsJoin, true⟩) with
    | none => rw [hsc] at hval; contradiction
    | some _ =>
      rw [hsc] at hval; dsimp only at hval
      cases hsx : validateRotPlanWithFlat allowHdr exitP (if dir then armEF else armTF)
          (inVD + ts.length + hdrStepCount hdr) (inLD + 2)
          ((inLEb.insert inLD ⟨ts, false⟩).insert (inLD + 1) ⟨tsJoin, true⟩) with
      | none => rw [hsx] at hval; contradiction
      | some _ =>
        rw [hsx] at hval; dsimp only at hval
        refine ⟨⟨_, by rw [hsjv]; rfl⟩, ⟨_, by rw [hsc]; rfl⟩, ⟨_, by rw [hsx]; rfl⟩,
          ⟨inLEb.insert inLD ⟨ts, true⟩, ?_⟩⟩
        cases hse : validateRotPlanWithFlat allowHdr entryP k inVD (inLD + 1)
            (inLEb.insert inLD ⟨ts, true⟩) with
        | none => rw [hse] at hval; contradiction
        | some _ => rfl

private theorem tysDecEq_self (dts : List Ty) : tysDecEq dts dts = isTrue rfl := by
  cases h : tysDecEq dts dts with
  | isFalse hne => exact absurd rfl hne
  | isTrue _ => rfl

private abbrev mkJoinLblPhoas {rs : List Ty} (ts tsJoin : List Ty) (joinMask : List Bool)
    (outLD_J : Nat) (args : Tup (Arg K) ts) : RotL K KL rs tsJoin :=
  .expand fun joinArgs => .jump (ts := filterTys ts joinMask ++ tsJoin) outLD_J
    (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) joinArgs)

private abbrev mkJoinLblFlat {rs : List Ty} (ts tsJoin : List Ty) (joinMask : List Bool)
    (outLD_J : Nat) (args : Tup (Arg K) ts) : RotLFlat rs tsJoin :=
  .expand fun od ld joinArgs => .jump (idxLabel ld outLD_J)
    (idxArgs od (LoopRotate.tupAppend (tupSelectArgs ts joinMask args) joinArgs))

private theorem emitLoopJoinFlat_eq {rs : List Ty} (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (joinMask : List Bool) (contP entryP : RotPlan)
    {ts tsJoin : List Ty} {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × OptArg K t)} {ls : List ((ts : List Ty) × RotL K KL rs ts)}
    {inVD inLD outVD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)} {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (hdrBody k : TFlat rs) {inLEb : Trie ((ts : List Ty) × BoolL ts)}
    {sh : Trie Unit} {armT armE : TFlat rs} {nv' : Nat}
    (hvhF : validateHdrFlat hdr hdrBody (inVD + ts.length) (inLD + 2)
      ((inLEb.insert inLD ⟨ts, false⟩).insert (inLD + 1) ⟨tsJoin, true⟩) =
      some (sh, armT, armE, nv'))
    (hhb0 : hdrBody.wfCheck (pushTypes ts Γ) ([tsJoin] ++ [ts] ++ Δ) = true)
    (hk0 : k.wfCheck Γ (pushTypes [ts] Δ) = true)
    (hsc_val : ValEx (allowHdr || isPartialMasks hdr contMasks) contP (if dir then armT else armE)
      (inVD + ts.length + hdrStepCount hdr) (inLD + 2))
    (hse_val : ValEx allowHdr entryP k inVD (inLD + 1))
    (hΓ : CtxTypes Γ vs) (hm : TrieCtxMatch inVD inVE vs)
    (hΔ : CtxTypes Δ ls) (hrl : TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls)
    (ih_cont : ∀ (allow' : Bool) {Γ Δ vs ls inVD inLD outVD outLD inVE inLE} (tf : TFlat rs),
      ValEx allow' contP tf inVD inLD →
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
      TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteRotWith allow' contP (denote (OptArg K) (RotL K KL rs) tf vs ls))
          outVD outLD =
        rewriteRotWithFlat allow' contP tf inVD inVE inLD inLE outVD outLD)
    (ih_entry : ∀ {Γ Δ vs ls inVD inLD outVD outLD inVE inLE} (tf : TFlat rs),
      ValEx allowHdr entryP tf inVD inLD →
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
      TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteRotWith allowHdr entryP (denote (OptArg K) (RotL K KL rs) tf vs ls))
          outVD outLD =
        rewriteRotWithFlat allowHdr entryP tf inVD inVE inLD inLE outVD outLD)
    (outLD_J outLD_l : Nat)
    (mkHdrCont : KL (rotSig hdr contMasks ts) → Tup (Arg K) ts → Expr K KL rs)
    (mkHdrContFlat : Nat → Nat → Nat → Tup (Arg K) ts → TFlat rs)
    (hmk : ∀ J_rot curVD curLD args,
      mkHdrContFlat J_rot curVD curLD args = toTFlat (mkHdrCont J_rot args) curVD curLD) :
    toTFlat
      (if isPartialMasks hdr contMasks = true then
        Expr.group (sig := [rotSig hdr contMasks ts, ts])
          (fun (J_rot, J_hdr, _) => Blocks.cons (fun rotParams =>
            rewriteRotWith true contP (hdrPeel dir true hdr contMasks rotParams
              (denote (OptArg K) (RotL K KL rs) hdrBody
                (pushTup (someVarsToOpt (splitTail hdr contMasks rotParams)) vs)
                (⟨tsJoin, mkJoinLblPhoas ts tsJoin joinMask outLD_J
                    (toArgTup (splitTail hdr contMasks rotParams))⟩ ::
                  ⟨ts, RotL.expandOrKeep (mkHdrCont J_rot) J_hdr⟩ :: ls))))
            (Blocks.cons (fun hdrParams => mkHdrCont J_rot (toArgTup hdrParams)) Blocks.nil))
          (fun (J_rot, _) => rewriteRotWith allowHdr entryP
            (denote (OptArg K) (RotL K KL rs) k vs (⟨ts, RotL.expand (mkHdrCont J_rot)⟩ :: ls)))
      else
        Expr.group (sig := [rotSig hdr contMasks ts])
          (fun (J_rot, _) => Blocks.cons (fun rotParams =>
            rewriteRotWith allowHdr contP (hdrPeel dir true hdr contMasks rotParams
              (denote (OptArg K) (RotL K KL rs) hdrBody
                (pushTup (someVarsToOpt (splitTail hdr contMasks rotParams)) vs)
                (⟨tsJoin, mkJoinLblPhoas ts tsJoin joinMask outLD_J
                    (toArgTup (splitTail hdr contMasks rotParams))⟩ ::
                  ⟨ts, RotL.expand (mkHdrCont J_rot)⟩ :: ls))))
            Blocks.nil)
          (fun (J_rot, _) => rewriteRotWith allowHdr entryP
            (denote (OptArg K) (RotL K KL rs) k vs (⟨ts, RotL.expand (mkHdrCont J_rot)⟩ :: ls))))
      outVD outLD_l =
    if isPartialMasks hdr contMasks = true then
      let J_rot := outLD_l
      let J_hdr := outLD_l + 1
      let outLD' := outLD_l + 2
      let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
      let xs := splitTail hdr contMasks rotParams
      let xsArgs := toArgTup xs
      let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
          (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
        | some (arm, iv', ie') =>
          rewriteRotWithFlat true contP arm iv' ie' (inLD + 2)
            ((inLE.insert inLD ⟨ts, .expandOrKeep (mkHdrContFlat J_rot) J_hdr⟩).insert
              (inLD + 1) ⟨tsJoin, mkJoinLblFlat ts tsJoin joinMask outLD_J xsArgs⟩)
            (outVD + (rotSig hdr contMasks ts).length) outLD'
        | none => .hlt
      let b1 := mkHdrContFlat J_rot (outVD + ts.length) outLD' (toArgTup (Tup.levels ts outVD))
      TFlat.group (sig := [rotSig hdr contMasks ts, ts])
        (TBlocks.cons b0 (TBlocks.cons b1 TBlocks.nil))
        (rewriteRotWithFlat allowHdr entryP k inVD inVE (inLD + 1)
          (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩) outVD outLD')
    else
      let J_rot := outLD_l
      let outLD' := outLD_l + 1
      let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
      let xs := splitTail hdr contMasks rotParams
      let xsArgs := toArgTup xs
      let b0 := match hdrPeelFlat dir true hdr contMasks rotParams hdrBody
          (inVD + ts.length) (insertTupEnv inVD inVE (someVarsToOpt xs)) with
        | some (arm, iv', ie') =>
          rewriteRotWithFlat allowHdr contP arm iv' ie' (inLD + 2)
            ((inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩).insert
              (inLD + 1) ⟨tsJoin, mkJoinLblFlat ts tsJoin joinMask outLD_J xsArgs⟩)
            (outVD + (rotSig hdr contMasks ts).length) outLD'
        | none => .hlt
      TFlat.group (sig := [rotSig hdr contMasks ts])
        (TBlocks.cons b0 TBlocks.nil)
        (rewriteRotWithFlat allowHdr entryP k inVD inVE (inLD + 1)
          (inLE.insert inLD ⟨ts, .expand (mkHdrContFlat J_rot)⟩) outVD outLD') := by
  have mkJoinRel (args : Tup (Arg K) ts) :
      RotLFlatMatch tsJoin (mkJoinLblFlat (rs := rs) ts tsJoin joinMask outLD_J args)
        (mkJoinLblPhoas (rs := rs) ts tsJoin joinMask outLD_J args) := fun _ _ _ => rfl
  cases hpart : isPartialMasks hdr contMasks with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    dsimp only [toTFlat, toTBlocks, Tup.levels]
    let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
    let xs := splitTail hdr contMasks rotParams
    let xsArgs := toArgTup xs
    have hpeel := hdrPeelFlat_of_validateHdr dir true hdr contMasks rotParams hdrBody
      (Γ := pushTypes ts Γ) (Δ := [tsJoin] ++ [ts] ++ Δ) (vs := pushTup (someVarsToOpt xs) vs)
      (inVD := inVD + ts.length) (inVE := insertTupEnv inVD inVE (someVarsToOpt xs))
      hvhF (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hhb0
    rcases hpeel with ⟨iv', ie', Γ', vs', hiv', hpeel_eq, hΓ', hm', hwf', hpeel_den⟩
    subst hiv'
    have htrue_eq : (true == dir) = dir := by cases dir <;> rfl
    simp only [htrue_eq] at hpeel_eq hwf' hpeel_den
    rw [hpeel_eq]; dsimp only [Blocks.get, pushTup]
    have hrel_exp : RotLFlatMatch ts (.expand (mkHdrContFlat outLD_l))
        (.expand (mkHdrCont outLD_l)) := fun od ld args => hmk outLD_l od ld args
    have hΔ_c := CtxTypes.cons (v := mkJoinLblPhoas ts tsJoin joinMask outLD_J xsArgs)
      (CtxTypes.cons (v := RotL.expand (mkHdrCont outLD_l)) hΔ)
    have hden_c := hpeel_den
      (⟨tsJoin, mkJoinLblPhoas ts tsJoin joinMask outLD_J xsArgs⟩ ::
        ⟨ts, RotL.expand (mkHdrCont outLD_l)⟩ :: ls) hΔ_c
    simp only [hpart, Bool.or_false] at hsc_val
    have hb0 := ih_cont allowHdr (if dir then armT else armE) hsc_val
      hΓ' hm' hΔ_c ((hrl.cons hrel_exp).cons (mkJoinRel xsArgs)) hwf'
      (outVD := outVD + (rotSig hdr contMasks ts).length) (outLD := outLD_l + 1)
    have hk' := ih_entry k hse_val hΓ hm
      (CtxTypes.cons (v := RotL.expand (mkHdrCont outLD_l)) hΔ)
      (hrl.cons hrel_exp) hk0 (outVD := outVD) (outLD := outLD_l + 1)
    exact congr (congrArg TFlat.group (congrArg (TBlocks.cons · .nil) (hden_c ▸ hb0))) hk'
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    dsimp only [toTFlat, toTBlocks, Tup.levels]
    let rotParams := Tup.levels (rotSig hdr contMasks ts) outVD
    let xs := splitTail hdr contMasks rotParams
    let xsArgs := toArgTup xs
    have hpeel := hdrPeelFlat_of_validateHdr dir true hdr contMasks rotParams hdrBody
      (Γ := pushTypes ts Γ) (Δ := [tsJoin] ++ [ts] ++ Δ) (vs := pushTup (someVarsToOpt xs) vs)
      (inVD := inVD + ts.length) (inVE := insertTupEnv inVD inVE (someVarsToOpt xs))
      hvhF (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hhb0
    rcases hpeel with ⟨iv', ie', Γ', vs', hiv', hpeel_eq, hΓ', hm', hwf', hpeel_den⟩
    subst hiv'
    have htrue_eq : (true == dir) = dir := by cases dir <;> rfl
    simp only [htrue_eq] at hpeel_eq hwf' hpeel_den
    rw [hpeel_eq]; dsimp only [Blocks.get, pushTup]
    have hrel_ek : RotLFlatMatch ts (.expandOrKeep (mkHdrContFlat outLD_l) (outLD_l + 1))
        (.expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)) :=
      ⟨rfl, fun od ld args => hmk outLD_l od ld args⟩
    have hrel_exp : RotLFlatMatch ts (.expand (mkHdrContFlat outLD_l))
        (.expand (mkHdrCont outLD_l)) := fun od ld args => hmk outLD_l od ld args
    have hΔ_c := CtxTypes.cons (v := mkJoinLblPhoas ts tsJoin joinMask outLD_J xsArgs)
      (CtxTypes.cons (v := RotL.expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)) hΔ)
    have hden_c := hpeel_den
      (⟨tsJoin, mkJoinLblPhoas ts tsJoin joinMask outLD_J xsArgs⟩ ::
        ⟨ts, RotL.expandOrKeep (mkHdrCont outLD_l) (outLD_l + 1)⟩ :: ls) hΔ_c
    simp only [hpart, Bool.or_true] at hsc_val
    have hb0 := ih_cont true (if dir then armT else armE) hsc_val
      hΓ' hm' hΔ_c ((hrl.cons hrel_ek).cons (mkJoinRel xsArgs)) hwf'
      (outVD := outVD + (rotSig hdr contMasks ts).length) (outLD := outLD_l + 2)
    have hb1 := (hmk outLD_l (outVD + ts.length) (outLD_l + 2)
      (toArgTup (Tup.levels ts outVD))).symm
    have hk' := ih_entry k hse_val hΓ hm
      (CtxTypes.cons (v := RotL.expand (mkHdrCont outLD_l)) hΔ)
      (hrl.cons hrel_exp) hk0 (outVD := outVD) (outLD := outLD_l + 2)
    exact congr (congrArg TFlat.group (congr (congrArg TBlocks.cons (hden_c ▸ hb0))
      (congrArg (TBlocks.cons · .nil) hb1))) hk'

private theorem blocks_get_here {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {sig : List (List Ty)} (b : Tup V ts → Expr V L rs) (bs : Blocks V L rs sig)
    (xs : Tup V ts) : (Blocks.cons b bs).get .here xs = b xs := rfl

private theorem unwrapJoinBody_cons_self {V : Ty → Type} {L : List Ty → Type}
    {rs ts tsJoin : List Ty}
    (joinBs : Tup (RotL V L rs) [ts] → Tup (OptArg V) ts →
      Tup (RotL V L rs) [tsJoin] → Blocks (OptArg V) (RotL V L rs) rs [tsJoin])
    (hdrBody : Tup (RotL V L rs) [ts] → Tup (OptArg V) ts →
      Tup (RotL V L rs) [tsJoin] → Expr (OptArg V) (RotL V L rs) rs)
    (jLoop : RotL V L rs ts) (xs : Tup (OptArg V) ts) (joinLbl : RotL V L rs tsJoin) :
    unwrapJoinBody (fun Js => .cons (fun x =>
      .group (sig := [tsJoin]) (joinBs Js x) (hdrBody Js x)) .nil) jLoop xs joinLbl =
      hdrBody (jLoop, ()) xs (joinLbl, ()) := by
  dsimp only [unwrapJoinBody, unwrapJoinExpr]
  rw [blocks_get_here]; dsimp only
  rw [tysDecEq_self tsJoin]

public theorem groupRotJoinFlat_eq {rs : List Ty} (allowHdr dir : Bool) (hdr : HdrPlan)
    (contMasks : List (List Bool)) (exitMode : ExitMode) (joinMask : List Bool)
    (joinP contP exitP entryP : RotPlan)
    (ih_join : ∀ {Γ Δ vs ls inVD inLD outVD outLD inVE inLE} (tf : TFlat rs),
      ValEx allowHdr joinP tf inVD inLD →
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
      TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteRotWith allowHdr joinP (denote (OptArg K) (RotL K KL rs) tf vs ls))
          outVD outLD =
        rewriteRotWithFlat allowHdr joinP tf inVD inVE inLD inLE outVD outLD)
    (ih_cont : ∀ (allow' : Bool) {Γ Δ vs ls inVD inLD outVD outLD inVE inLE} (tf : TFlat rs),
      ValEx allow' contP tf inVD inLD →
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
      TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteRotWith allow' contP (denote (OptArg K) (RotL K KL rs) tf vs ls))
          outVD outLD =
        rewriteRotWithFlat allow' contP tf inVD inVE inLD inLE outVD outLD)
    (ih_exit : ∀ {Γ Δ vs ls inVD inLD outVD outLD inVE inLE} (tf : TFlat rs),
      ValEx allowHdr exitP tf inVD inLD →
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
      TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteRotWith allowHdr exitP (denote (OptArg K) (RotL K KL rs) tf vs ls))
          outVD outLD =
        rewriteRotWithFlat allowHdr exitP tf inVD inVE inLD inLE outVD outLD)
    (ih_entry : ∀ {Γ Δ vs ls inVD inLD outVD outLD inVE inLE} (tf : TFlat rs),
      ValEx allowHdr entryP tf inVD inLD →
      CtxTypes Γ vs → TrieCtxMatch inVD inVE vs → CtxTypes Δ ls →
      TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls → tf.wfCheck Γ Δ = true →
      toTFlat (rewriteRotWith allowHdr entryP (denote (OptArg K) (RotL K KL rs) tf vs ls))
          outVD outLD =
        rewriteRotWithFlat allowHdr entryP tf inVD inVE inLD inLE outVD outLD)
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × OptArg K t)} {ls : List ((ts : List Ty) × RotL K KL rs ts)}
    {inVD inLD outVD outLD : Nat}
    {inVE : Trie ((t : Ty) × OptArg K t)}
    {inLE : Trie ((ts : List Ty) × RotLFlat rs ts)}
    (tf : TFlat rs)
    (hval : ValEx allowHdr
      (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP) tf inVD inLD)
    (hΓ : CtxTypes Γ vs) (hm : TrieCtxMatch inVD inVE vs)
    (hΔ : CtxTypes Δ ls) (hrl : TrieRelMatch (RotLFlatMatch (rs := rs)) inLD inLE ls)
    (hwf : tf.wfCheck Γ Δ = true) :
    toTFlat (rewriteRotWith allowHdr
        (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP)
        (denote (OptArg K) (RotL K KL rs) tf vs ls)) outVD outLD =
      rewriteRotWithFlat allowHdr
        (.groupRotJoin dir hdr contMasks exitMode joinMask joinP contP exitP entryP)
        tf inVD inVE inLD inLE outVD outLD := by
  rcases hval with ⟨inLEb, hval⟩
  cases tf with
  | let_ | roAddr | load | store | call | callTable | stackalloc
  | jnz | jump | ret | exit | hlt =>
    dsimp only [validateRotPlanWithFlat] at hval; contradiction
  | group bs k =>
    rename_i sig
    cases sig with
    | nil => cases bs; dsimp only [validateRotPlanWithFlat] at hval; contradiction
    | cons ts sig' =>
      cases sig' with
      | cons _ _ =>
        cases bs; rename_i bs'; cases bs'
        dsimp only [validateRotPlanWithFlat] at hval; contradiction
      | nil =>
        cases bs with
        | cons b bs' =>
          cases bs'
          obtain ⟨hb0, hk0⟩ := wf_group hwf; obtain ⟨hb1, _⟩ := wf_cons hb0
          cases has : asSingleJoinGroup b with
          | none =>
            dsimp only [validateRotPlanWithFlat] at hval; rw [has] at hval; contradiction
          | some valJ =>
            rcases valJ with ⟨tsJoin, joinBody, hdrBody⟩
            have hvalCopy := hval
            dsimp only [validateRotPlanWithFlat] at hvalCopy
            rw [has] at hvalCopy; dsimp only at hvalCopy
            cases b with
            | let_ | roAddr | load | store | call | callTable | stackalloc
            | jnz | jump | ret | exit | hlt =>
              dsimp only [asSingleJoinGroup] at has; contradiction
            | group joinBs hdrBody' =>
              rename_i jSig
              cases jSig with
              | nil => dsimp only [asSingleJoinGroup] at has; contradiction
              | cons tsJoin' jSig' =>
                cases jSig' with
                | cons _ _ => dsimp only [asSingleJoinGroup] at has; contradiction
                | nil =>
                  cases joinBs with
                  | cons joinBody' jb' =>
                    cases jb'
                    dsimp only [asSingleJoinGroup] at has
                    injection has with hEq; cases hEq
                    obtain ⟨hjb0, hhb0⟩ := wf_group hb1; obtain ⟨hjb1, _⟩ := wf_cons hjb0
                    cases hsjv : validateRotPlanWithFlat allowHdr joinP joinBody
                        (inVD + ts.length + tsJoin.length) (inLD + 2)
                        ((inLEb.insert inLD ⟨ts, false⟩).insert (inLD + 1) ⟨tsJoin, false⟩) with
                    | none => rw [hsjv] at hvalCopy; contradiction
                    | some sj =>
                      rw [hsjv] at hvalCopy; dsimp only [Bind.bind, Option.bind] at hvalCopy
                      cases hchkJ : checkDeadMask inVD sj ts joinMask with
                      | false => rw [hchkJ] at hvalCopy; contradiction
                      | true =>
                        rw [hchkJ] at hvalCopy
                        rw [Bool.not_true, ite_eq_right Bool.false_ne_true] at hvalCopy
                        cases hvhF : validateHdrFlat hdr hdrBody (inVD + ts.length) (inLD + 2)
                            ((inLEb.insert inLD ⟨ts, false⟩).insert
                              (inLD + 1) ⟨tsJoin, true⟩) with
                        | none => rw [hvhF] at hvalCopy; contradiction
                        | some valF =>
                            rcases valF with ⟨shF, armTF, armEF, nv'F⟩
                            obtain ⟨hsj_val, hsc_val, hsx_val, hse_val⟩ :=
                              valEx_groupRotJoin rfl hsjv hvhF hval
                            let inLE_dead := inLE.insert inLD ⟨ts, .dead⟩
                            let inLE_jDead := inLE_dead.insert (inLD + 1) ⟨tsJoin, .dead⟩
                            have hrl_dead : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + 1)
                                inLE_dead (⟨ts, .dead⟩ :: ls) := hrl.cons trivial
                            have hrl_jDead : TrieRelMatch (RotLFlatMatch (rs := rs)) (inLD + 2)
                                inLE_jDead (⟨tsJoin, .dead⟩ :: ⟨ts, .dead⟩ :: ls) :=
                              hrl_dead.cons trivial
                            have hΔ_b : CtxTypes (ts :: Δ) (⟨ts, RotL.dead⟩ :: ls) :=
                              CtxTypes.cons (v := RotL.dead) hΔ
                            have hΔ_jDead : CtxTypes (tsJoin :: ts :: Δ)
                                (⟨tsJoin, RotL.dead⟩ :: ⟨ts, RotL.dead⟩ :: ls) :=
                              CtxTypes.cons (v := RotL.dead) hΔ_b
                            let mkJoinLbl := mkJoinLblPhoas (rs := rs) ts tsJoin joinMask outLD
                            let mkJoinFlat := mkJoinLblFlat (rs := rs) ts tsJoin joinMask outLD
                            have mkJoinRel (args : Tup (Arg K) ts) :
                                RotLFlatMatch tsJoin (mkJoinFlat args) (mkJoinLbl args) :=
                              fun _ _ _ => rfl
                            dsimp only [denote, denoteB, rewriteRotWithFlat, asSingleJoinGroup,
                              rewriteRotWith]
                            rw [blocks_get_here]; dsimp only
                            let joinParams := Tup.levels (filterTys ts joinMask ++ tsJoin) outVD
                            let xsLive := (LoopRotate.tupSplit (filterTys ts joinMask) joinParams).1
                            let joinVars :=
                              (LoopRotate.tupSplit (filterTys ts joinMask) joinParams).2
                            let xsOpt := tupWiden ts joinMask xsLive
                            have hJoinBlk : toTFlat (rewriteRotWith allowHdr joinP
                                  (denote (OptArg K) (RotL K KL rs) joinBody
                                    (pushTup (someVarsToOpt joinVars) (pushTup xsOpt vs))
                                    (⟨tsJoin, RotL.dead⟩ :: ⟨ts, RotL.dead⟩ :: ls)))
                                  (outVD + (filterTys ts joinMask ++ tsJoin).length) (outLD + 1) =
                                rewriteRotWithFlat allowHdr joinP joinBody
                                  (inVD + ts.length + tsJoin.length)
                                  (insertTupEnv (inVD + ts.length) (insertTupEnv inVD inVE xsOpt)
                                    (someVarsToOpt joinVars))
                                  (inLD + 2) inLE_jDead
                                  (outVD + (filterTys ts joinMask ++ tsJoin).length)
                                  (outLD + 1) :=
                              ih_join joinBody hsj_val
                                (CtxTypes.push _ (CtxTypes.push _ hΓ))
                                (trieCtxMatch_insertTupEnv
                                  (trieCtxMatch_insertTupEnv hm xsOpt) (someVarsToOpt joinVars))
                                hΔ_jDead hrl_jDead hjb1
                            let outLD_loop := outLD + 1
                            cases exitMode with
                            | inline =>
                              dsimp only [toTFlat, toTBlocks, Tup.levels, exitLabels, pushTup,
                                List.length]
                              rw [blocks_get_here]; dsimp only
                              rw [tysDecEq_self tsJoin]; dsimp only
                              rw [blocks_get_here]
                              simp only [unwrapJoinBody_cons_self, Nat.zero_add]
                              have heloop := emitLoopJoinFlat_eq allowHdr dir hdr contMasks
                                joinMask contP entryP hdrBody k hvhF hhb0 hk0 hsc_val hse_val
                                hΓ hm hΔ hrl ih_cont ih_entry (outVD := outVD) outLD outLD_loop
                                (fun J_rot args => hdrEmit dir args args hdr contMasks []
                                  (denote (OptArg K) (RotL K KL rs) hdrBody
                                    (pushTup (someArgsToOpt args) vs)
                                    (⟨tsJoin, mkJoinLbl args⟩ :: ⟨ts, RotL.dead⟩ :: ls))
                                  (fun rotArgs => Expr.jump J_rot rotArgs)
                                  (fun exitExpr _ => rewriteRotWith allowHdr exitP exitExpr))
                                (fun J_rot curVD curLD args =>
                                  hdrEmitFlat (tailC := ts) (tailX := ts) dir args args hdr
                                    contMasks [] hdrBody (inVD + ts.length)
                                    (insertTupEnv inVD inVE (someArgsToOpt args)) (inLD + 2)
                                    (inLE_dead.insert (inLD + 1) ⟨tsJoin, mkJoinFlat args⟩)
                                    curVD curLD
                                    (fun od rotArgs =>
                                      TFlat.jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                                    (fun ex iv ie od _ => rewriteRotWithFlat allowHdr exitP ex iv ie
                                      (inLD + 2) (inLE_dead.insert (inLD + 1)
                                        ⟨tsJoin, mkJoinFlat args⟩) od curLD)) ?_
                              · exact congr (congrArg TFlat.group
                                  (congrArg (TBlocks.cons · .nil) hJoinBlk)) heloop
                              · intro J_rot curVD curLD args
                                symm
                                refine hdrEmitFlat_eq dir args args hdr contMasks [] hdrBody hvhF
                                  (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _)
                                  (CtxTypes.cons (v := mkJoinLbl args) hΔ_b)
                                  (hrl_dead.cons (mkJoinRel args)) hhb0 _ _ (fun _ _ => rfl) _ _ ?_
                                intro iv' ie' Γ' vs' od _ hiv' hΓ' hm' hwf'; subst hiv'
                                exact ih_exit (if dir then armEF else armTF) hsx_val hΓ' hm'
                                  (CtxTypes.cons (v := mkJoinLbl args) hΔ_b)
                                  (hrl_dead.cons (mkJoinRel args)) hwf'
                            | wrap xsMask hMasks =>
                              dsimp only [toTFlat, toTBlocks, Tup.levels, exitLabels, pushTup,
                                List.length]
                              rw [blocks_get_here]; dsimp only
                              rw [tysDecEq_self tsJoin]; dsimp only
                              rw [blocks_get_here]
                              simp only [unwrapJoinBody_cons_self, Nat.zero_add]
                              let J_exit := outLD_loop
                              let outLD_w := outLD_loop + 1
                              let exitParams := Tup.levels (exitSig hdr hMasks xsMask ts) outVD
                              let xsTail := splitTail hdr hMasks exitParams
                              let xsOptE := tupWiden ts xsMask xsTail
                              let xsDummy := optVarsToArgs xsOptE
                              have hpeel := hdrPeelFlat_of_validateHdr dir false hdr hMasks
                                exitParams hdrBody (Γ := pushTypes ts Γ)
                                (Δ := [tsJoin] ++ [ts] ++ Δ) (vs := pushTup xsOptE vs)
                                (inVD := inVD + ts.length) (inVE := insertTupEnv inVD inVE xsOptE)
                                hvhF (CtxTypes.push _ hΓ) (trieCtxMatch_insertTupEnv hm _) hhb0
                              rcases hpeel with
                                ⟨iv', ie', Γ', vs', hiv', hpeel_eq, hΓ', hm', hwf', hpeel_den⟩
                              subst hiv'
                              have hfalse_eq : (false == dir) = !dir := by cases dir <;> rfl
                              have hif_eq :
                                  (if !dir then armTF else armEF) =
                                    (if dir then armEF else armTF) := by
                                cases dir <;> rfl
                              simp only [hfalse_eq, hif_eq] at hpeel_eq hwf' hpeel_den
                              rw [hpeel_eq]; dsimp only [Blocks.get, exitLabels, pushTup]
                              have hΔ_hx := CtxTypes.cons (v := mkJoinLbl xsDummy) hΔ_b
                              have hrl_hx := hrl_dead.cons (mkJoinRel xsDummy)
                              have hden_ex := hpeel_den (⟨tsJoin, mkJoinLbl xsDummy⟩ ::
                                ⟨ts, RotL.dead⟩ :: ls) hΔ_hx
                              have hex_rw := ih_exit (if dir then armEF else armTF) hsx_val hΓ' hm'
                                hΔ_hx hrl_hx hwf'
                                (outVD := outVD + (exitSig hdr hMasks xsMask ts).length)
                                (outLD := outLD_w)
                              have heloop := emitLoopJoinFlat_eq allowHdr dir hdr contMasks
                                joinMask contP entryP hdrBody k hvhF hhb0 hk0 hsc_val hse_val
                                hΓ hm hΔ hrl ih_cont ih_entry (outVD := outVD) outLD outLD_w
                                (fun J_rot args => hdrEmit dir args (tupSelectArgs ts xsMask args)
                                  hdr contMasks hMasks
                                  (denote (OptArg K) (RotL K KL rs) hdrBody
                                    (pushTup (someArgsToOpt args) vs)
                                    (⟨tsJoin, mkJoinLbl args⟩ :: ⟨ts, RotL.dead⟩ :: ls))
                                  (fun rotArgs => Expr.jump J_rot rotArgs)
                                  (fun _ exArgs => Expr.jump J_exit exArgs))
                                (fun J_rot curVD curLD args =>
                                  hdrEmitFlat (tailC := ts) (tailX := filterTys ts xsMask)
                                    dir args (tupSelectArgs ts xsMask args) hdr contMasks hMasks
                                    hdrBody (inVD + ts.length)
                                    (insertTupEnv inVD inVE (someArgsToOpt args)) (inLD + 2)
                                    (inLE_dead.insert (inLD + 1) ⟨tsJoin, mkJoinFlat args⟩)
                                    curVD curLD
                                    (fun od rotArgs =>
                                      TFlat.jump (idxLabel curLD J_rot) (idxArgs od rotArgs))
                                    (fun _ _ _ od exArgs =>
                                      TFlat.jump (idxLabel curLD J_exit) (idxArgs od exArgs))) ?_
                              · exact congr (congrArg TFlat.group (congrArg (TBlocks.cons · .nil)
                                    hJoinBlk))
                                  (congr (congrArg TFlat.group (congrArg (TBlocks.cons · .nil)
                                    (hden_ex ▸ hex_rw))) heloop)
                              · intro J_rot curVD curLD args
                                symm
                                exact hdrEmitFlat_eq dir args (tupSelectArgs ts xsMask args) hdr
                                  contMasks hMasks hdrBody hvhF (CtxTypes.push _ hΓ)
                                  (trieCtxMatch_insertTupEnv hm _)
                                  (CtxTypes.cons (v := mkJoinLbl args) hΔ_b)
                                  (hrl_dead.cons (mkJoinRel args)) hhb0 _ _ (fun _ _ => rfl) _ _
                                  (fun _ _ _ _ _ _ _ _ _ _ => rfl)

end OptFlatLoop
end LeanQbe.T
