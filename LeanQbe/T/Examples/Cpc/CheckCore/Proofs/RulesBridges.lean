/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rules.Datatypes
public import LeanQbe.T.Examples.Cpc.Rules.Quant
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.RulesCnfBridges
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Semantic Bridges for Algebraic Datatypes & Quantifiers (`RulesBridges`)

Re-exports `RulesCnfBridges` (`rawTseitinStepOk_sound`, `rawTseitinStepOk_soundDt`,
`not_rawDtQuantStepOk_of_qf_noDt`) and proves `<= std3` semantic soundness over `d : DagView`
(`PROB ‖ CERT.NODEX`) for all 8 algebraic datatype rules (`0x00D0..0x00D8`, `DagDtSplitOk`,
`DagDtCoreOk`, `DagDtCycleOk`) and 3 iterative-worklist quantifier/Skolem substitution rules
(`0x00C0..0x00C2`, `DagSubstRel`, `DagQuantSubstOk`), establishing
`rawDtQuantStepOk_soundDt : StepRuleSoundDt RawDtQuantStepOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs

open LeanQbe.T.Native LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules

/-! ## 1. `.fullDtQuant` Algebraic Datatype Rule Soundness (`0x00D0..0x00D8`) -/

private theorem arr_getElem?_some_lt {α : Type} {a : Array α} {i : Nat} {v : α}
    (h : a[i]? = some v) : i < a.size := by
  by_cases hlt : i < a.size
  · exact hlt
  · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h

private theorem sigma_castSortVal_eq {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort}
    (h : σ₁ = σ₂) (x : M.Val σ₁) :
    (⟨σ₁, x⟩ : DynVal M.R M.U M.D) = ⟨σ₂, castSortVal h x⟩ := by cases h; rfl

private theorem sigma_cast_trans {sig : Sig} {M : Model sig} {σ₀ σ₁ σ₂ : SmtSort}
    (h₁ : σ₀ = σ₁) (h₂ : σ₁ = σ₂) (x : M.Val σ₀) :
    (⟨σ₁, castSortVal h₁ x⟩ : DynVal M.R M.U M.D) = ⟨σ₂, castSortVal (h₁.trans h₂) x⟩ := by
  cases h₁; cases h₂; rfl

private theorem castSortVal_of_dynEq {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort}
    {x : M.Val σ₁} {y : M.Val σ₂}
    (he : (⟨σ₁, x⟩ : DynVal M.R M.U M.D) = ⟨σ₂, y⟩) (h : σ₁ = σ₂) :
    castSortVal h x = y := by cases he; rfl

private theorem nat_add1_sub1 {a k : Nat} (hk : 1 ≤ k) : a + 1 + (k - 1) = a + k := by
  rw [Nat.add_assoc, Nat.add_sub_of_le hk]

private theorem nat_sub1_lt {k n : Nat} (hk1 : 1 ≤ k) (hkn : k < n) : k - 1 < n - 1 :=
  Nat.sub_lt_sub_right hk1 hkn

private theorem nat_add_succ_eq {a k : Nat} : a + (k + 1) = a + 1 + k := by
  rw [Nat.add_comm k 1, ← Nat.add_assoc]

private theorem nat_lt_of_succ_lt_sub {k n : Nat} (h : k < n - 1) : k + 1 < n := by
  have h1 := Nat.add_lt_add_right h 1
  have hn : 1 ≤ n := by
    cases n with | zero => cases h | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  rwa [Nat.sub_add_cancel hn] at h1

private theorem nat_eq_zero_or_one {k : Nat} (h : k < 2) : k = 0 ∨ k = 1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k' => exact Or.inr (congrArg Nat.succ (Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ h)))

private theorem dtCtorDecl_mem {dw : DtDeclWire} {cw : DtCtorWire} (hcw : cw ∈ dw.ctors.toList) :
    ({ ctorSym := cw.ctorSym.toNat
       selSyms := cw.selSyms.toList.map UInt32.toNat } : DtCtorDecl) ∈
      (dw.ctors.toList.map fun c =>
        ({ ctorSym := c.ctorSym.toNat, selSyms := c.selSyms.toList.map UInt32.toNat } :
          DtCtorDecl)) :=
  List.mem_map.mpr ⟨cw, hcw, rfl⟩

private theorem argsVal_ext {R : Type} {U D : Nat → Type} :
    ∀ {dom : List SmtSort} (a b : ArgsVal R U D dom),
      (∀ j : Fin dom.length, argsValGet a j = argsValGet b j) → a = b
  | [], .nil, .nil, _ => rfl
  | _ :: _, .cons x xs, .cons y ys, h => by
    have h0 : x = y := h ⟨0, Nat.zero_lt_succ _⟩
    rw [h0, argsVal_ext xs ys fun ⟨j, hj⟩ => h ⟨j + 1, Nat.succ_lt_succ hj⟩]

private theorem argsVal_singleton_eq {sig : Sig} {M : Model sig}
    {sdom : List SmtSort} {σ : SmtSort} (hdom : sdom = [σ])
    (a : M.Args sdom) (x : M.Val σ) {h0lt : 0 < sdom.length} {hdom0 : sdom[0]'h0lt = σ}
    (h0 : castSortVal hdom0 (argsValGet a ⟨0, h0lt⟩) = x) :
    a = hdom ▸ ArgsVal.cons x ArgsVal.nil := by
  subst hdom; cases a with
  | cons y ys => cases ys with | nil => exact congrArg (ArgsVal.cons · .nil) h0

private theorem castDynArgs?_spec {R : Type} {U D : Nat → Type} :
    ∀ (dom : List SmtSort) (vals : List (DynVal R U D)) (hlen : dom.length = vals.length),
      (∀ k (hk : k < dom.length), (vals[k]'(hlen ▸ hk)).1 = dom[k]) →
      ∃ args : ArgsVal R U D dom,
        castDynArgs? dom vals = some args ∧
        ∀ k (hk : k < dom.length), vals[k]'(hlen ▸ hk) = ⟨dom[k], argsValGet args ⟨k, hk⟩⟩
  | [], [], _, _ => ⟨.nil, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: _, [], hlen, _ => nomatch hlen
  | [], _ :: _, hlen, _ => nomatch hlen
  | σ :: σs, ⟨σ', v⟩ :: vs, hlen, hs => by
    have h0 : σ' = σ := hs 0 (Nat.zero_lt_succ _)
    subst h0
    rcases castDynArgs?_spec σs vs (Nat.succ.inj hlen)
      (fun k hk => hs (k + 1) (Nat.succ_lt_succ hk)) with ⟨xs, hxs, hget⟩
    refine ⟨.cons v xs, by
      dsimp only [castDynArgs?, Bind.bind, Option.bind]; rw [castDynVal?_self, hxs], fun k hk => ?_⟩
    cases k with
    | zero => rfl
    | succ k' => exact hget k' (Nat.lt_of_succ_lt_succ hk)

private theorem symAppArgsMatchB_get {acc : Array ValidNodeInfo} :
    ∀ {argIds : List Nat} {dom : List SmtSort},
      symAppArgsMatchB acc argIds dom = true →
      ∃ hlen : argIds.length = dom.length,
        ∀ k (hk : k < dom.length),
          ∃ hc : (argIds[k]'(hlen.symm ▸ hk)) < acc.size,
            (acc[argIds[k]'(hlen.symm ▸ hk)]'hc).sort = dom[k]
  | [], [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | c :: cs, σ :: σs, h => by
    unfold symAppArgsMatchB at h
    by_cases hc : c < acc.size; rotate_left; · simp only [hc, ↓reduceDIte] at h; cases h
    simp only [hc, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
    rcases symAppArgsMatchB_get h.2 with ⟨hlen, hrest⟩
    refine ⟨congrArg Nat.succ hlen, fun k hk => ?_⟩
    cases k with
    | zero => exact ⟨hc, h.1⟩
    | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk)

private theorem extractValidatedDtWires?_mem_inv
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} :
    ∀ {ds : List DtDeclWire} {specs : List (Nat × List (List SmtSort))} {dw : DtDeclWire},
      extractValidatedDtWires? sorts syms ds = some specs → dw ∈ ds →
      ∃ dtId ctorArgLists,
        sorts[dw.sortId.toNat]? = some (.dt dtId) ∧
        dw.ctors.toList.mapM (validateDtCtorWire? sorts syms dw.sortId dtId) = some ctorArgLists
  | [], _, _, _, hmem => by cases hmem
  | d0 :: tl, _, dw, hex, hmem => by
    unfold extractValidatedDtWires? at hex
    by_cases hemp : d0.ctors.isEmpty = true; · simp only [hemp, ↓reduceIte] at hex; cases hex
    rw [ite_eq_right hemp] at hex
    cases hsd0 : sorts[d0.sortId.toNat]? with
    | none => rw [hsd0] at hex; cases hex
    | some s0 =>
      cases s0 <;> try (rw [hsd0] at hex; cases hex)
      rename_i dtId0
      rw [hsd0] at hex; dsimp only [Bind.bind, Option.bind] at hex
      cases hmap : d0.ctors.toList.mapM (validateDtCtorWire? sorts syms d0.sortId dtId0) with
      | none => rw [hmap] at hex; cases hex
      | some cal =>
        rw [hmap] at hex; dsimp only at hex
        cases htl : extractValidatedDtWires? sorts syms tl with
        | none => rw [htl] at hex; cases hex
        | some _ =>
          rcases List.mem_cons.mp hmem with rfl | hmemTl
          · exact ⟨dtId0, cal, hsd0, hmap⟩
          · exact extractValidatedDtWires?_mem_inv htl hmemTl

private theorem list_mapM_mem_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β} {x : α},
      xs.mapM f = some ys → x ∈ xs → ∃ y, f x = some y
  | [], _, _, _, hm => by cases hm
  | a :: as, _, x, h, hm => by
    simp only [List.mapM_cons, Bind.bind, Option.bind] at h
    cases hfa : f a with
    | none => rw [hfa] at h; cases h
    | some b =>
      rw [hfa] at h; dsimp only at h
      cases hrest : as.mapM f with
      | none => rw [hrest] at h; cases h
      | some _ =>
        rcases List.mem_cons.mp hm with rfl | htl
        · exact ⟨b, hfa⟩
        · exact list_mapM_mem_some hrest htl

private theorem chk_eq2_sort {acc : Array ValidNodeInfo} {c0 c1 : Nat} {s : SmtSort}
    (hc0 : c0 < acc.size) (hc1 : c1 < acc.size)
    (h : checkOpTypingB acc .eq [c0, c1] s = true) :
    acc[c1].sort = acc[c0].sort := by
  change (((if _ : c1 < acc.size then acc[c1].sort else .bool) ==
      (if _ : c0 < acc.size then acc[c0].sort else .bool) && true) && s == .bool) = true at h
  rw [dite_eq_left hc0, dite_eq_left hc1, Bool.and_true] at h
  exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).1

private theorem eval_eq_dyn (tm : TheoryModel) (s σ : SmtSort) (x y : Value tm.R tm.U tm.D σ) :
    evalTheoryOp? tm .eq s [⟨σ, x⟩, ⟨σ, y⟩] = some ⟨.bool, x = y⟩ := by
  have hcd : castDynList? σ [(⟨σ, x⟩ : DynVal tm.R tm.U tm.D), ⟨σ, y⟩] = some [x, y] := by
    change Option.bind (castDynVal? σ (⟨σ, x⟩ : DynVal tm.R tm.U tm.D)) (fun a =>
      Option.bind (Option.bind (castDynVal? σ (⟨σ, y⟩ : DynVal tm.R tm.U tm.D))
        (fun b => some [b])) (fun tl => some (a :: tl))) = _
    rw [castDynVal?_self, castDynVal?_self]; rfl
  unfold evalTheoryOp?; dsimp only [Bind.bind, Option.bind]; rw [hcd]

section FullDtRules
variable {d : DagView} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo}

private theorem dtDeclWire_validated
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    {dts : Array DtDeclWire} (hdec : decodeDtTable? d.prob.dt = some dts)
    {dw : DtDeclWire} (hdw : dw ∈ dts.toList) :
    ∃ dtId : Nat,
      d.sortOfExt dw.sortId.toNat = .dt dtId ∧
      ({ dtId := dtId
         ctors := dw.ctors.toList.map fun cw =>
           { ctorSym := cw.ctorSym.toNat
             selSyms := cw.selSyms.toList.map UInt32.toNat } } : DtDecl) ∈
        Wire.probToDtDecls d.prob ∧
      ∀ cw ∈ dw.ctors.toList,
        ∀ sym, d.symRec? cw.ctorSym.toNat = some sym → sym.kind = .ctorSym := by
  rcases validateDagTablesMode?_full_decomp hvt with
    ⟨_, _, haSExt, _, haSySz, _, pSorts, pSyms, _, _, _, _, _, hpfxS, hpfxSy, _, hvp, hsP, hsyP, _⟩
  unfold validateProbTablesMode? at hvp
  by_cases hwfF : (!d.prob.wellFramedB) = true; · simp only [hwfF, ↓reduceIte] at hvp; cases hvp
  simp only [hwfF, hsP, hsyP, Bind.bind, Option.bind] at hvp
  by_cases hdtF : (!dtDeclsWfWithTablesB pSorts pSyms d.prob.dt) = true
  · simp only [hdtF, ↓reduceIte] at hvp; cases hvp
  have hdtT : dtDeclsWfWithTablesB pSorts pSyms d.prob.dt = true := by
    cases h : dtDeclsWfWithTablesB pSorts pSyms d.prob.dt with
    | false => exact absurd (by rw [h]; rfl) hdtF | true => rfl
  unfold dtDeclsWfWithTablesB at hdtT; rw [hdec] at hdtT; dsimp only at hdtT
  cases hex : extractValidatedDtWires? pSorts pSyms dts.toList with
  | none => rw [hex] at hdtT; cases hdtT
  | some _ =>
    rcases extractValidatedDtWires?_mem_inv hex hdw with ⟨dtId, _, hsPGet, hmapC⟩
    have hltP := arr_getElem?_some_lt hsPGet
    have hsPVal : pSorts[dw.sortId.toNat]'hltP = .dt dtId :=
      Option.some.inj ((Array.getElem?_eq_getElem hltP).symm.trans hsPGet)
    have hsortExt : d.sortOfExt dw.sortId.toNat = .dt dtId := by
      have h1 := hpfxS.2 dw.sortId.toNat hltP; rw [hsPVal] at h1
      unfold DagView.sortOfExt; rw [← haSExt, h1]; rfl
    refine ⟨dtId, hsortExt, ?_, fun cw hcw sym hsymRec => ?_⟩
    · unfold Wire.probToDtDecls; simp only [hsP, hdec, List.mem_filterMap]
      exact ⟨dw, hdw, by simp [hsPGet]⟩
    · rcases list_mapM_mem_some hmapC hcw with ⟨_, hvc⟩
      unfold validateDtCtorWire? at hvc
      cases hsyPGet : pSyms[cw.ctorSym.toNat]? with
      | none => rw [hsyPGet] at hvc; cases hvc
      | some kf =>
        rcases kf with ⟨k0, fs0⟩; rw [hsyPGet, hsPGet] at hvc
        dsimp only [Bind.bind, Option.bind] at hvc
        cases hbad : ((k0 != .ctorSym || SmtSort.dt dtId != .dt dtId ||
            fs0.ret != .dt dtId) || fs0.args.length != cw.selSyms.size) with
        | true => rw [hbad] at hvc; cases hvc
        | false =>
          simp only [Bool.or_eq_false_iff] at hbad
          have hk0 : k0 = .ctorSym := by cases k0 <;> first | rfl | cases hbad.1.1.1
          have hltSyP := arr_getElem?_some_lt hsyPGet
          have hltSyAll : cw.ctorSym.toNat < d.nSyms :=
            haSySz ▸ Nat.lt_of_lt_of_le hltSyP hpfxSy.1
          rcases allSyms_full_spec hvt hltSyAll with ⟨sym', hsym', hallSy, _⟩
          cases Option.some.inj (hsymRec.symm.trans hsym')
          have h1 := hpfxSy.2 cw.ctorSym.toNat hltSyP
          have h2 : pSyms[cw.ctorSym.toNat]'hltSyP = (k0, fs0) :=
            Option.some.inj ((Array.getElem?_eq_getElem hltSyP).symm.trans hsyPGet)
          rw [h2] at h1
          exact (congrArg Prod.fst (Option.some.inj (h1.symm.trans hallSy))).symm.trans hk0

private theorem holdsNodeExt_eq_iff
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.eq.toUInt16) :
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.holdsNodeExt M i env ↔
        d.evalNodeExt? M nr.a0.toNat env = d.evalNodeExt? M nr.a1.toNat env) := by
  have hi := nodeRec?_some_lt hr
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M env
  have hopS : NodeOp.ofUInt16? nr.op = some .eq := by rw [hop]; rfl
  rcases pureDag_in2_spec hctx hi hr har hopS (by decide) with ⟨hc0, hc1, pref, hsz, hprefS, hty⟩
  have hsEq : d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat :=
    (hprefS _ (hsz.symm ▸ hc0)).symm.trans
      ((chk_eq2_sort (hsz.symm ▸ hc0) (hsz.symm ▸ hc1) hty).symm.trans (hprefS _ (hsz.symm ▸ hc1)))
  have hev0 := (evalNodeExt?_some_of_validate hvt hsb M (Nat.lt_trans hc0 hi) env).2
  have hev1 := (evalNodeExt?_some_of_validate hvt hsb M (Nat.lt_trans hc1 hi) env).2
  let v0 := d.evalValExt M nr.a0.toNat env
  let v1 := castSortVal hsEq.symm (d.evalValExt M nr.a1.toNat env)
  have hev1' : d.evalNodeExt? M nr.a1.toNat env = some ⟨d.nodeSortExt nr.a0.toNat, v1⟩ :=
    hev1.trans (congrArg some (sigma_castSortVal_eq hsEq.symm _))
  have hevI := hctx.in2Eq i hi nr .eq ⟨.bool, v0 = v1⟩ hr har hopS (by decide) rfl hc0 hc1
    (by change evalTheoryOp? (toTheoryModel M) .eq _
          [⟨d.nodeSortExt nr.a0.toNat, v0⟩,
           ⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat env⟩] = _
        have hd1 : (⟨d.nodeSortExt nr.a1.toNat, d.evalValExt M nr.a1.toNat env⟩ :
            DynVal (toTheoryModel M).R (toTheoryModel M).U (toTheoryModel M).D) =
            ⟨d.nodeSortExt nr.a0.toNat, v1⟩ := sigma_castSortVal_eq hsEq.symm _
        rw [hd1]; exact eval_eq_dyn (toTheoryModel M) _ _ v0 v1)
  refine ⟨hc0, hc1, hsEq, (hctx.holdsEq i hi).trans ?_⟩
  rw [hevI, hev0, hev1']
  exact ⟨fun hv => by dsimp only [dynHolds, v0] at hv; rw [hv],
    fun hsome => eq_of_heq (Sigma.mk.inj (Option.some.inj hsome)).2⟩

private theorem holdsNodeExt_dtTester_iff
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .inline2) (hop : nr.op = NodeOp.dtTester.toUInt16) :
    ∃ (dtId : Nat) (x : M.D dtId),
      nr.a1.toNat < i ∧ d.nodeSortExt nr.a1.toNat = .dt dtId ∧
      d.evalNodeExt? M nr.a1.toNat env = some ⟨.dt dtId, x⟩ ∧
      (d.holdsNodeExt M i env ↔ isCtorVal M dtId nr.a0.toNat x) := by
  have hi := nodeRec?_some_lt hr
  rcases allNodes_full_local_spec hvt hi with
    ⟨r', _, _, _, _, pref, hr', _, _, _, hpsz, hppfx, _, _, hrec⟩
  cases Option.some.inj (hr'.symm.trans hr)
  rcases validateNodeRecMode?_full_meta hrec with ⟨_, op, hopS, _, _, _, _, hext⟩
  have hopEq : op = .dtTester := Option.some.inj (hopS.symm.trans (by rw [hop]; rfl))
  dsimp only [ExtNodeSpec] at hext; rw [har] at hext
  rcases hext (by rw [hopEq]; rfl) with ⟨_, hScrutP, dtId, hscrSort, _⟩
  have hScrut : nr.a1.toNat < i := hpsz ▸ hScrutP
  have ha1Lt : nr.a1.toNat < d.nNodes := Nat.lt_trans hScrut hi
  have hsA1 : d.nodeSortExt nr.a1.toNat = .dt dtId := by
    rcases allNodes_full_local_spec hvt ha1Lt with ⟨_, _, _, _, _, _, _, hgetA, hsA, _⟩
    exact hsA.symm.trans ((congrArg ValidNodeInfo.sort
      (Option.some.inj ((hppfx.2 nr.a1.toNat hScrutP).symm.trans hgetA))).symm.trans hscrSort)
  rcases (evalNodeExt?_some_of_validate hvt hsb M ha1Lt env).1 with ⟨v1, hev1⟩
  let x : M.D dtId := castSortVal hsA1 v1
  have hev1' : d.evalNodeExt? M nr.a1.toNat env = some ⟨.dt dtId, x⟩ :=
    hev1.trans (congrArg some (sigma_castSortVal_eq hsA1 v1))
  refine ⟨dtId, x, hScrut, hsA1, hev1', ?_⟩
  unfold DagView.holdsNodeExt; rw [evalNodeExt?_eq d M i env]; unfold evalDagStepExt?
  simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har,
    show (NodeOp.dtTester == .dtTester) = true from rfl, ↓reduceIte, hScrut, ↓reduceDIte,
    hev1', Bind.bind, Option.bind]; rfl

private theorem evalNodeExt?_symRef_nonVar
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {i : Nat} {nr : NodeRec} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .symRef) (hop : nr.op = NodeOp.symRef.toUInt16)
    (hnv : ∀ sym, d.symRec? nr.a0.toNat = some sym → sym.kind ≠ .varSym) :
    ∃ (hc : nr.a0.toNat < d.sigExt.funs.length)
      (hret : (d.sigExt.funs.get ⟨nr.a0.toNat, hc⟩).ret = d.nodeSortExt i)
      (hdom : (d.sigExt.funs.get ⟨nr.a0.toNat, hc⟩).args = []),
      d.evalNodeExt? M i env =
        some ⟨d.nodeSortExt i,
          castSortVal hret (M.symApply ⟨nr.a0.toNat, hc⟩ (hdom ▸ ArgsVal.nil))⟩ := by
  have hi := nodeRec?_some_lt hr
  rcases allNodes_full_local_spec hvt hi with
    ⟨r', _, locSorts, locSyms, _, _, hr', _, _, _, _, _, hpfxSy, hlocS, hrec⟩
  cases Option.some.inj (hr'.symm.trans hr)
  rcases validateNodeRecMode?_full_meta hrec with ⟨hs, op, hopS, _, _, _, _, hext⟩
  have hopEq : op = .symRef := Option.some.inj (hopS.symm.trans (by rw [hop]; rfl))
  dsimp only [ExtNodeSpec] at hext; rw [har, hopEq] at hext
  rcases hext with ⟨hbad, hSymL, hargs0, hretL⟩
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, haSySz, _⟩
  have hSym : nr.a0.toNat < d.nSyms := haSySz ▸ Nat.lt_of_lt_of_le hSymL hpfxSy.1
  have hc : nr.a0.toNat < d.sigExt.funs.length := by rw [d.sigExt_funs_length]; exact hSym
  rcases allSyms_full_spec hvt hSym with ⟨sym, hsymRec, hallSy, hsigEq, _, hlenAr⟩
  have hlocEq := Option.some.inj ((hpfxSy.2 nr.a0.toNat hSymL).symm.trans hallSy)
  have hdom : (d.sigExt.funs.get ⟨nr.a0.toNat, hc⟩).args = [] := by
    rw [hsigEq, ← congrArg (fun p => p.2.args) hlocEq]; exact hargs0
  have hret : (d.sigExt.funs.get ⟨nr.a0.toNat, hc⟩).ret = d.nodeSortExt i := by
    rw [hsigEq, ← congrArg (fun p => p.2.ret) hlocEq, hretL hs, hlocS hs]
  have har0 : sym.arity = 0 := by
    have h0 : sym.arity.toNat = 0 := by rw [← hlenAr, ← hsigEq, hdom]; rfl
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
  have hvarF : (sym.kind == .varSym) = false := by
    cases hk : sym.kind <;> first | exact (hnv sym hsymRec hk).elim | rfl
  have hcastNil : ∀ (dom : List SmtSort) (hd : dom = []),
      castDynArgs? (R := M.R) (U := M.U) (D := M.D) dom [] = some (hd ▸ ArgsVal.nil) := by
    rintro _ rfl; rfl
  refine ⟨hc, hret, hdom, ?_⟩
  rw [evalNodeExt?_eq d M i env]; unfold evalDagStepExt?
  simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hbad, Bool.false_eq_true, ↓reduceIte,
    hSym, ↓reduceDIte, hsymRec, har0, show ((0 : UInt32) != 0) = false by decide, hvarF,
    hcastNil _ hdom, Bind.bind, Option.bind]
  exact congrArg some (sigma_castSortVal_eq hret _)

private theorem evalNodeExt?_symApp_spec
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {i : Nat} {nr : NodeRec} {csym : UInt32} (hr : d.nodeRec? i = some nr)
    (har : nr.ar = .symApp) (hop : nr.op = NodeOp.symApp.toUInt16)
    (hp0 : (d.poolForNode i)[nr.a0.toNat]? = some csym) :
    ∃ (hc : csym.toNat < d.sigExt.funs.length)
      (hret : (d.sigExt.funs.get ⟨csym.toNat, hc⟩).ret = d.nodeSortExt i)
      (hlen : (d.sigExt.funs.get ⟨csym.toNat, hc⟩).args.length = nr.a1.toNat - 1)
      (args : M.Args (d.sigExt.funs.get ⟨csym.toNat, hc⟩).args),
      d.evalNodeExt? M i env =
        some ⟨d.nodeSortExt i, castSortVal hret (M.symApply ⟨csym.toNat, hc⟩ args)⟩ ∧
      ∀ k (hk : k < nr.a1.toNat - 1),
        ∃ aid : UInt32,
          (d.poolForNode i)[nr.a0.toNat + 1 + k]? = some aid ∧ aid.toNat < i ∧
          d.evalNodeExt? M aid.toNat env =
            some ⟨(d.sigExt.funs.get ⟨csym.toNat, hc⟩).args[k]'(hlen.symm ▸ hk),
              argsValGet args ⟨k, hlen.symm ▸ hk⟩⟩ := by
  have hi := nodeRec?_some_lt hr
  rcases allNodes_full_local_spec hvt hi with
    ⟨r', _, locSorts, locSyms, _, pref, hr', _, _, _, hpsz, hppfx, hpfxSy, hlocS, hrec⟩
  cases Option.some.inj (hr'.symm.trans hr)
  rcases validateNodeRecMode?_full_meta hrec with ⟨hs, op, hopS, _, _, _, _, hext⟩
  have hopEq : op = .symApp := Option.some.inj (hopS.symm.trans (by rw [hop]; rfl))
  dsimp only [ExtNodeSpec] at hext; rw [har, hopEq] at hext
  rcases hext with ⟨hbad, hOff, hSymL0, argIds, hretL0, hpc, hmArgs0⟩
  have hcsymEq : (d.poolForNode i)[nr.a0.toNat]'hOff = csym :=
    Option.some.inj ((Array.getElem?_eq_getElem hOff).symm.trans hp0)
  have hSymL : csym.toNat < locSyms.size := hcsymEq ▸ hSymL0
  have hlocEntry : (locSyms[((d.poolForNode i)[nr.a0.toNat]'hOff).toNat]'hSymL0).2 =
      (locSyms[csym.toNat]'hSymL).2 := by simp [hcsymEq]
  have hretL : ∀ hs' : nr.sortId.toNat < locSorts.size,
      (locSyms[csym.toNat]'hSymL).2.ret = locSorts[nr.sortId.toNat] :=
    fun hs' => hlocEntry ▸ hretL0 hs'
  have hmArgs : symAppArgsMatchB pref argIds (locSyms[csym.toNat]'hSymL).2.args = true := by
    rwa [← hlocEntry]
  rcases validateDagTablesMode?_full_decomp hvt with ⟨_, _, _, _, haSySz, _⟩
  have hSym : csym.toNat < d.nSyms := haSySz ▸ Nat.lt_of_lt_of_le hSymL hpfxSy.1
  have hc : csym.toNat < d.sigExt.funs.length := by rw [d.sigExt_funs_length]; exact hSym
  rcases allSyms_full_spec hvt hSym with ⟨_, _, hallSy, hsigEq, _, _⟩
  have hfsEq : (locSyms[csym.toNat]'hSymL).2 = d.sigExt.funs.get ⟨csym.toNat, hc⟩ := by
    rw [hsigEq]
    exact congrArg Prod.snd (Option.some.inj ((hpfxSy.2 csym.toNat hSymL).symm.trans hallSy))
  rw [hfsEq] at hretL hmArgs
  have hret : (d.sigExt.funs.get ⟨csym.toNat, hc⟩).ret = d.nodeSortExt i :=
    (hretL hs).trans (hlocS hs)
  rw [hpsz] at hpc
  rcases extractBoundedPoolChildren?_of_extractPoolChildren?
    (d.poolForNode i) i (nr.a0.toNat + 1) (nr.a1.toNat - 1) argIds hpc with ⟨bArgs, hbArgs, hbMap⟩
  rcases extractPoolChildren?_map_range (d.poolForNode i) i (nr.a1.toNat - 1) (nr.a0.toNat + 1) hpc
    with ⟨hpcLen, hpcBnd, hpcGet, _⟩
  rcases symAppArgsMatchB_get hmArgs with ⟨hmLen, hmSort⟩
  have hlen : (d.sigExt.funs.get ⟨csym.toNat, hc⟩).args.length = nr.a1.toNat - 1 :=
    hmLen.symm.trans hpcLen
  have hevSome (y : Nat) (hy : y < d.nNodes) :
      d.evalNodeExt? M y env = some ⟨d.nodeSortExt y, d.evalValExt M y env⟩ :=
    (evalNodeExt?_some_of_validate hvt hsb M hy env).2
  have heb : evalBoundedList? (fun y _ => d.evalNodeExt? M y env) bArgs =
      some (argIds.map fun y =>
        (⟨d.nodeSortExt y, d.evalValExt M y env⟩ : DynVal M.R M.U M.D)) := by
    have h1 : ∀ bs : List { c : Nat // c < i },
        evalBoundedList? (fun y _ => d.evalNodeExt? M y env) bs =
          some (bs.map fun x =>
            (⟨d.nodeSortExt x.1, d.evalValExt M x.1 env⟩ : DynVal M.R M.U M.D)) := by
      intro bs; induction bs with
      | nil => rfl
      | cons x tl ih => simp [evalBoundedList?, hevSome x.1 (Nat.lt_trans x.2 hi), ih]
    rw [h1, ← hbMap, List.map_map]; rfl
  let vals := argIds.map fun y => (⟨d.nodeSortExt y, d.evalValExt M y env⟩ : DynVal M.R M.U M.D)
  rcases castDynArgs?_spec (d.sigExt.funs.get ⟨csym.toNat, hc⟩).args vals
    (by simp [vals, hmLen])
    (fun k hk => by
      simp only [vals, List.getElem_map]
      rcases hmSort k hk with ⟨hcP, hsP⟩
      have hargLt : argIds[k]'(hmLen.symm ▸ hk) < d.nNodes := Nat.lt_trans (hpsz ▸ hcP) hi
      rcases allNodes_full_local_spec hvt hargLt with ⟨_, _, _, _, _, _, _, hgetA, hsA, _⟩
      exact hsA.symm.trans ((congrArg ValidNodeInfo.sort
        (Option.some.inj ((hppfx.2 _ hcP).symm.trans hgetA))).symm.trans hsP)) with
    ⟨args, hcast, hargsGet⟩
  refine ⟨hc, hret, hlen, args, ?_, fun k hk => ?_⟩
  · rw [evalNodeExt?_eq d M i env]; unfold evalDagStepExt?
    have hSym0 : ((d.poolForNode i)[nr.a0.toNat]'hOff).toNat < d.nSyms := hcsymEq ▸ hSym
    have hfinEq : (⟨((d.poolForNode i)[nr.a0.toNat]'hOff).toNat,
        by rw [d.sigExt_funs_length]; exact hSym0⟩ : Fin d.sigExt.funs.length) = ⟨csym.toNat, hc⟩ :=
      Fin.ext (congrArg UInt32.toNat hcsymEq)
    simp only [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hbad, Bool.false_eq_true, ↓reduceIte,
      hOff, hSym0, ↓reduceDIte, hbArgs, heb, Bind.bind, Option.bind]
    rw [hfinEq, hcast]; exact congrArg some (sigma_castSortVal_eq hret _)
  · rcases hpcGet k hk with ⟨aid, haid, hargK⟩
    have hkA : k < argIds.length := hpcLen.symm ▸ hk
    have haidEq : argIds[k]'hkA = aid.toNat :=
      Option.some.inj ((List.getElem?_eq_getElem hkA).symm.trans hargK)
    have haidLt : aid.toNat < i := hpcBnd aid.toNat (haidEq ▸ List.getElem_mem hkA)
    have hgk := hargsGet k (hlen.symm ▸ hk)
    simp only [vals, List.getElem_map] at hgk; rw [haidEq] at hgk
    exact ⟨aid, haid, haidLt,
      (hevSome aid.toNat (Nat.lt_trans haidLt hi)).trans (congrArg some hgk)⟩

private theorem evalNodeExt?_dtTermCtor
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {tid dtId : Nat} {csym : UInt32}
    (hs : d.nodeSortExt tid = .dt dtId) (hctor : dagDtTermCtor? d tid = some csym) :
    ∃ (hc : csym.toNat < d.sigExt.funs.length)
      (hret : (d.sigExt.funs.get ⟨csym.toNat, hc⟩).ret = .dt dtId)
      (args : M.Args (d.sigExt.funs.get ⟨csym.toNat, hc⟩).args),
      d.evalNodeExt? M tid env =
        some ⟨.dt dtId, castSortVal hret (M.symApply ⟨csym.toNat, hc⟩ args)⟩ := by
  unfold dagDtTermCtor? at hctor
  cases hr : d.nodeRec? tid with
  | none => rw [hr] at hctor; cases hctor
  | some nr =>
    rw [hr] at hctor; dsimp only at hctor
    by_cases hsr : (nr.ar == .symRef && nr.op == NodeOp.symRef.toUInt16 && nr.a1 == 0) = true
    · simp only [hsr, ↓reduceIte] at hctor
      by_cases hlt : nr.a0.toNat < d.prob.syms.size; rotate_left
      · simp only [hlt, ↓reduceDIte] at hctor; cases hctor
      simp only [hlt, ↓reduceDIte] at hctor
      by_cases hk : (d.prob.syms[nr.a0.toNat].kind == .ctorSym) = true; rotate_left
      · simp only [hk] at hctor; cases hctor
      simp only [hk, ↓reduceIte, Option.some.injEq] at hctor; subst hctor
      simp only [Bool.and_eq_true, beq_iff_eq] at hsr
      rcases evalNodeExt?_symRef_nonVar hvt M env hr ((arityCode_beq_iff _ _).mp hsr.1.1) hsr.1.2
        (fun sym hsym => by
          rw [d.symRec?_prob hlt, Option.some.injEq] at hsym; subst hsym
          rw [(symKind_beq_iff _ _).mp hk]; decide) with ⟨hc, hret, hdom, hev⟩
      exact ⟨hc, hret.trans hs, hdom ▸ ArgsVal.nil,
        hev.trans (congrArg some (sigma_cast_trans hret hs _))⟩
    · rw [ite_eq_right hsr] at hctor
      by_cases hsa : (nr.ar == .symApp && nr.op == NodeOp.symApp.toUInt16 &&
          decide (2 ≤ nr.a1.toNat)) = true; rotate_left
      · rw [ite_eq_right hsa] at hctor; cases hctor
      rw [ite_eq_left hsa] at hctor
      cases hp0 : (d.poolForNode tid)[nr.a0.toNat]? with
      | none => rw [hp0] at hctor; cases hctor
      | some c0 =>
        rw [hp0] at hctor; dsimp only at hctor
        by_cases hlt : c0.toNat < d.prob.syms.size; rotate_left
        · simp only [hlt, ↓reduceDIte] at hctor; cases hctor
        simp only [hlt, ↓reduceDIte] at hctor
        by_cases hk : (d.prob.syms[c0.toNat].kind == .ctorSym) = true; rotate_left
        · rw [ite_eq_right hk] at hctor; cases hctor
        simp only [hk, ↓reduceIte, Option.some.injEq] at hctor; subst hctor
        simp only [Bool.and_eq_true, beq_iff_eq] at hsa
        rcases evalNodeExt?_symApp_spec hvt hsb M env hr
          ((arityCode_beq_iff _ _).mp hsa.1.1) hsa.1.2 hp0 with ⟨hc, hret, _, args, hev, _⟩
        exact ⟨hc, hret.trans hs, args, hev.trans (congrArg some (sigma_cast_trans hret hs _))⟩

private theorem evalNodeExt?_selApp_on_ctor
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {selNode : Nat} {scrutTid : UInt32} {lnr : NodeRec} {selSym : UInt32}
    {dtDecl : DtDecl} {cDecl : DtCtorDecl}
    (hdMem : dtDecl ∈ Wire.probToDtDecls d.prob) (hcMem : cDecl ∈ dtDecl.ctors)
    {hc : cDecl.ctorSym < d.sigExt.funs.length}
    {hret : (d.sigExt.funs.get ⟨cDecl.ctorSym, hc⟩).ret = .dt dtDecl.dtId}
    (cArgs : M.Args (d.sigExt.funs.get ⟨cDecl.ctorSym, hc⟩).args)
    (j : Fin (d.sigExt.funs.get ⟨cDecl.ctorSym, hc⟩).args.length)
    (hselMem : cDecl.selSyms[j.val]? = some selSym.toNat)
    (hlnr : d.nodeRec? selNode = some lnr) (hlAr : lnr.ar = .symApp)
    (hlOp : lnr.op = NodeOp.symApp.toUInt16) (hl2 : lnr.a1 = 2)
    (hselP : (d.poolForNode selNode)[lnr.a0.toNat]? = some selSym)
    (hscrutP : (d.poolForNode selNode)[lnr.a0.toNat + 1]? = some scrutTid)
    (hevScrut : d.evalNodeExt? M scrutTid.toNat env =
      some ⟨.dt dtDecl.dtId, castSortVal hret (M.symApply ⟨cDecl.ctorSym, hc⟩ cArgs)⟩)
    (hsEq : d.nodeSortExt selNode = (d.sigExt.funs.get ⟨cDecl.ctorSym, hc⟩).args.get j) :
    d.evalNodeExt? M selNode env =
      some ⟨(d.sigExt.funs.get ⟨cDecl.ctorSym, hc⟩).args.get j, argsValGet cArgs j⟩ := by
  have hl2N : lnr.a1.toNat = 2 := by rw [hl2]; rfl
  rcases evalNodeExt?_symApp_spec hvt hsb M env hlnr hlAr hlOp hselP with
    ⟨hselLt, hretSel, hlenSel, selArgs, hevSel, hgetSel⟩
  have h0lt : 0 < lnr.a1.toNat - 1 := hl2N ▸ (by decide : 0 < 2 - 1)
  have h0dom : 0 < (d.sigExt.funs.get ⟨selSym.toNat, hselLt⟩).args.length := hlenSel.symm ▸ h0lt
  rcases hgetSel 0 h0lt with ⟨aid0, haid0, _, hevAid0⟩
  rw [Nat.add_zero, hscrutP, Option.some.injEq] at haid0; subst haid0
  rw [hevScrut, Option.some.injEq] at hevAid0
  have hdom0 : (d.sigExt.funs.get ⟨selSym.toNat, hselLt⟩).args[0]'h0dom = .dt dtDecl.dtId :=
    (Sigma.mk.inj hevAid0).1.symm
  have hdom : (d.sigExt.funs.get ⟨selSym.toNat, hselLt⟩).args = [.dt dtDecl.dtId] := by
    have ⟨s0, hargs1⟩ : ∃ s0, (d.sigExt.funs.get ⟨selSym.toNat, hselLt⟩).args = [s0] := by
      cases hdL : (d.sigExt.funs.get ⟨selSym.toNat, hselLt⟩).args with
      | nil => rw [hdL, hl2N] at hlenSel; cases hlenSel
      | cons s0 tl =>
        cases tl with
        | nil => exact ⟨s0, rfl⟩
        | cons _ _ => rw [hdL, hl2N] at hlenSel; cases hlenSel
    have hs0Eq : s0 = .dt dtDecl.dtId := by
      have h0? : (d.sigExt.funs.get ⟨selSym.toNat, hselLt⟩).args[0]? = some (.dt dtDecl.dtId) :=
        (List.getElem?_eq_getElem h0dom).trans (congrArg some hdom0)
      rw [hargs1] at h0?; exact Option.some.inj h0?
    rw [hargs1, hs0Eq]
  let xCtor : M.D dtDecl.dtId := castSortVal hret (M.symApply ⟨cDecl.ctorSym, hc⟩ cArgs)
  have hselArgsEq : selArgs = hdom ▸ ArgsVal.cons xCtor ArgsVal.nil :=
    argsVal_singleton_eq hdom selArgs xCtor (castSortVal_of_dynEq hevAid0.symm hdom0)
  rw [hevSel, hselArgsEq,
    ← dtCollapseSelector_sound hdtAx hdMem hcMem hc hret j hselMem hselLt hdom
      (hretSel.trans hsEq) cArgs]
  exact congrArg some (sigma_cast_trans hretSel hsEq _)

private theorem dagDtSplitOk_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {concl : TermId} (h : DagDtSplitOk d concl.toNat) :
    d.holdsTermExt M concl := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases h with ⟨dts, dw, xTid, xnr, lits, hdec, hdw, hxRec, hsidEq, _, hform, hmatch⟩
  rcases dtDeclWire_validated hvt hdec hdw with ⟨dtId, hsortDw, hdMem, _⟩
  have hsX : d.nodeSortExt xTid.toNat = .dt dtId := by
    unfold DagView.nodeSortExt; simp only [hxRec, ← hsidEq]; exact hsortDw
  rcases (evalNodeExt?_some_of_validate hvt hsb M (nodeRec?_some_lt hxRec) VarEnv.empty).1
    with ⟨vx0, hevX0⟩
  let xVal : M.D dtId := castSortVal hsX vx0
  have hevX : d.evalNodeExt? M xTid.toNat VarEnv.empty = some ⟨.dt dtId, xVal⟩ :=
    hevX0.trans (congrArg some (sigma_castSortVal_eq hsX vx0))
  rcases dtSplit_sound hdtAx hdMem xVal with ⟨cd, hcdMem, his⟩
  rcases List.mem_map.mp hcdMem with ⟨cw, hcwMem, rfl⟩
  rcases List.mem_iff_getElem.mp hcwMem with ⟨c, hcL, rfl⟩
  have hcSz : c < dw.ctors.size := by simpa using hcL
  rcases hmatch c hcSz with ⟨lc, lnr, hlcGet, hlnr, hlAr, hlOp, hlA0, hlA1⟩
  have hlcHolds : d.holdsNodeExt M lc.toNat VarEnv.empty := by
    rcases holdsNodeExt_dtTester_iff hvt hsb M VarEnv.empty hlnr hlAr hlOp with
      ⟨dtId', x', _, _, hevX', hiff⟩
    rw [hlA1, hevX, Option.some.injEq] at hevX'
    cases SmtSort.dt.inj (Sigma.mk.inj hevX').1
    cases eq_of_heq (Sigma.mk.inj hevX').2
    exact hiff.mpr (by simpa [hlA0] using his)
  rcases hform with ⟨h1, hlitsEq⟩ | ⟨cnr, hcr, hopOr, ⟨har2, h2, hlitsEq⟩ |
      ⟨harP, _, hszEq, hlitsEq⟩⟩
  · cases Nat.lt_one_iff.mp (h1 ▸ hcSz)
    rw [hlitsEq, UInt32.ofNat_toNat] at hlcGet
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hlcGet; subst hlcGet; exact hlcHolds
  · have hor := (pureDag_holds_binBool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hcr har2 hopOr).2.2.2.2.2.2
    rw [hlitsEq] at hlcGet
    rcases nat_eq_zero_or_one (h2 ▸ hcSz) with rfl | rfl
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hlcGet; subst hlcGet
      exact hor.mpr (Or.inl hlcHolds)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hlcGet
      subst hlcGet; exact hor.mpr (Or.inr hlcHolds)
  · rcases pureDag_holds_pooled_or hctx hcr harP hopOr with ⟨_, _, hpoolB, hor⟩
    have hfmEq : ((List.range cnr.a1.toNat).filterMap fun k =>
        (d.poolForNode concl.toNat)[cnr.a0.toNat + k]?) =
        ((List.range cnr.a1.toNat).map fun k =>
          ((d.poolForNode concl.toNat)[cnr.a0.toNat + k]?).getD 0) := by
      have haux : ∀ ks : List Nat,
          (∀ k ∈ ks, ∃ ck, (d.poolForNode concl.toNat)[cnr.a0.toNat + k]? = some ck) →
          (ks.filterMap fun k => (d.poolForNode concl.toNat)[cnr.a0.toNat + k]?) =
            (ks.map fun k => ((d.poolForNode concl.toNat)[cnr.a0.toNat + k]?).getD 0) := by
        intro ks; induction ks with
        | nil => intro _; rfl
        | cons k tl ih =>
          intro hall; rcases hall k List.mem_cons_self with ⟨ck, hck⟩
          simp [hck, ih fun x hx => hall x (List.mem_cons_of_mem _ hx)]
      exact haux _ fun k hk =>
        let ⟨ck, hck, _⟩ := hpoolB k (List.mem_range.mp hk); ⟨ck, hck⟩
    have hcA1 : c < cnr.a1.toNat := hszEq.symm ▸ hcSz
    rw [hlitsEq, hfmEq, List.getElem?_map, List.getElem?_range hcA1] at hlcGet
    simp only [Option.map_some, Option.some.injEq] at hlcGet
    rcases hpoolB c hcA1 with ⟨ck, hck, _⟩
    rw [hck, Option.getD_some] at hlcGet; subst hlcGet
    exact hor.mpr ⟨c, hcA1, ck, hck, hlcHolds⟩

private theorem dagDt_injective_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {concl : TermId} (h : DagDtCoreOk d StepOp.dtInjective.toUInt16 concl.toNat) :
    d.holdsNodeExt M concl.toNat VarEnv.empty := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases h with ⟨l0, l1, eqTop, csym, tnr, anr, r1, r2, dtId, _, k, cw,
    hbin, hu0, _, htr, har, htar, htop, haar, haop, hsT0, hr1, hr2,
    hr1Ar, hr1Op, hr2Ar, hr2Op, ha1Eq, _, hp1, hp2,
    ⟨dts, hdec, dw, hdw, hsid, hcw, hcwSym, _⟩, hk1, hkLt, hka1, hka2⟩
  subst hcwSym
  rcases dtDeclWire_validated hvt hdec hdw with ⟨dtId', hsortDw, hdMem, _⟩
  cases SmtSort.dt.inj (hsT0.symm.trans (by
    unfold DagView.nodeSortExt; simp only [hr1, ← hsid]; exact hsortDw))
  rcases holdsNodeExt_eq_iff hvt hsb M VarEnv.empty htr htar htop with ⟨_, _, hsT01, hiffT⟩
  rcases holdsNodeExt_eq_iff hvt hsb M VarEnv.empty har haar haop with ⟨_, _, _, hiffA⟩
  have hor := (pureDag_binChildren_bool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbin).2.2.2.2.2.2
  have hnot := (pureDag_unwrapNot_holds hctx hu0).2.2.2.2
  cases Classical.em (d.holdsNodeExt M eqTop.toNat VarEnv.empty) with
  | inr hne => exact hor.mpr (Or.inl (hnot.mpr hne))
  | inl heqT =>
    apply hor.mpr; apply Or.inr; apply hiffA.mpr
    rcases evalNodeExt?_symApp_spec hvt hsb M VarEnv.empty hr1 hr1Ar hr1Op hp1 with
      ⟨hc1, hret1, _, args1, hev1, hget1⟩
    rcases evalNodeExt?_symApp_spec hvt hsb M VarEnv.empty hr2 hr2Ar hr2Op hp2 with
      ⟨hc2, hret2, _, args2, hev2, hget2⟩
    cases Subsingleton.elim hc2 hc1
    have heqEv := hiffT.mp heqT
    rw [hev1.trans (congrArg some (sigma_cast_trans hret1 hsT0 _)),
      hev2.trans (congrArg some (sigma_cast_trans hret2 (hsT01.symm.trans hsT0) _))] at heqEv
    have hargsEq : args1 = args2 := dtInjective_sound hdtAx hdMem (dtCtorDecl_mem hcw) hc1
      (hret1.trans hsT0) (eq_of_heq (Sigma.mk.inj (Option.some.inj heqEv)).2)
    have hkm1 : k - 1 < r1.a1.toNat - 1 := nat_sub1_lt hk1 hkLt
    rcases hget1 (k - 1) hkm1 with ⟨aid1, haid1, _, hevA1⟩
    rcases hget2 (k - 1) (ha1Eq ▸ hkm1) with ⟨aid2, haid2, _, hevA2⟩
    rw [nat_add1_sub1 hk1, hka1, Option.some.injEq] at haid1
    rw [nat_add1_sub1 hk1, hka2, Option.some.injEq] at haid2
    subst haid1; subst haid2; rw [hevA1, hevA2, hargsEq]

private theorem dagDt_clash_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {concl : TermId} (h : DagDtCoreOk d StepOp.dtClash.toUInt16 concl.toNat) :
    d.holdsNodeExt M concl.toNat VarEnv.empty := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases h with ⟨eqTid, c1, c2, enr, nr1, dtId, hu, _, her, hear, heop, hs0, hnr1,
    hctor1, hctor2, hne, ⟨dts, hdec, dw, hdw, hsid, ⟨cw1, hcw1, hcs1⟩, ⟨cw2, hcw2, hcs2⟩⟩⟩
  subst hcs1; subst hcs2
  rcases dtDeclWire_validated hvt hdec hdw with ⟨dtId', hsortDw, hdMem, _⟩
  cases SmtSort.dt.inj (hs0.symm.trans (by
    unfold DagView.nodeSortExt; simp only [hnr1, ← hsid]; exact hsortDw))
  rcases holdsNodeExt_eq_iff hvt hsb M VarEnv.empty her hear heop with ⟨_, _, hs01, hiffE⟩
  rcases evalNodeExt?_dtTermCtor hvt hsb M VarEnv.empty hs0 hctor1 with ⟨hc1, hr1, a1, hev1⟩
  rcases evalNodeExt?_dtTermCtor hvt hsb M VarEnv.empty (hs01.symm.trans hs0) hctor2 with
    ⟨hc2, hr2, a2, hev2⟩
  apply (pureDag_unwrapNot_holds hctx hu).2.2.2.2.mpr; intro heqH
  have heqEv := hiffE.mp heqH; rw [hev1, hev2] at heqEv
  exact dtClash_sound hdtAx hdMem (dtCtorDecl_mem hcw1) (dtCtorDecl_mem hcw2)
    (fun he => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he)))
    hc1 hr1 a1 hc2 hr2 a2 (eq_of_heq (Sigma.mk.inj (Option.some.inj heqEv)).2)

private theorem dagDt_collapseSelector_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {concl : TermId} (h : DagDtCoreOk d StepOp.dtCollapseSelector.toUInt16 concl.toNat) :
    d.holdsNodeExt M concl.toNat VarEnv.empty := by
  rcases h with ⟨enr, lnr, anr, selSym, appTid, csym, dtId, _, j, cw,
    her, hear, heop, hlnr, hlar, hlop, hl2, hselP, happP, hanr, haar, haop, _, hsApp, hctorP,
    ⟨dts, hdec, dw, hdw, hsid, hcw, hcwSym, _⟩, _, hjA, hselJ, hrhsP⟩
  subst hcwSym
  rcases dtDeclWire_validated hvt hdec hdw with ⟨dtId', hsortDw, hdMem, _⟩
  cases SmtSort.dt.inj (hsApp.symm.trans (by
    unfold DagView.nodeSortExt; simp only [hanr, ← hsid]; exact hsortDw))
  rcases holdsNodeExt_eq_iff hvt hsb M VarEnv.empty her hear heop with ⟨_, ha1C, hsLR, hiffE⟩
  rcases evalNodeExt?_symApp_spec hvt hsb M VarEnv.empty hanr haar haop hctorP with
    ⟨hcC, hretC, hlenC, cArgs, hevApp, hgetC⟩
  have hjA' : j < anr.a1.toNat - 1 := Nat.lt_sub_of_add_lt hjA
  have hjDom : j < (d.sigExt.funs.get ⟨cw.ctorSym.toNat, hcC⟩).args.length := hlenC.symm ▸ hjA'
  rcases hgetC j hjA' with ⟨aidJ, haidJ, _, hevRhs⟩
  rw [hrhsP, Option.some.injEq] at haidJ; subst haidJ
  have hsRhsEq : d.nodeSortExt enr.a1.toNat =
      (d.sigExt.funs.get ⟨cw.ctorSym.toNat, hcC⟩).args.get ⟨j, hjDom⟩ := by
    rw [(evalNodeExt?_some_of_validate hvt hsb M (Nat.lt_trans ha1C (nodeRec?_some_lt her))
      VarEnv.empty).2] at hevRhs
    exact (Sigma.mk.inj (Option.some.inj hevRhs)).1
  have hselMem : (cw.selSyms.toList.map UInt32.toNat)[j]? = some selSym.toNat := by
    rw [List.getElem?_map, Array.getElem?_toList, hselJ]; rfl
  exact hiffE.mpr ((evalNodeExt?_selApp_on_ctor hvt hsb M VarEnv.empty hdtAx hdMem
    (dtCtorDecl_mem hcw) cArgs ⟨j, hjDom⟩ hselMem hlnr hlar hlop hl2 hselP happP
    (hevApp.trans (congrArg some (sigma_cast_trans hretC hsApp _)))
    (hsLR.trans hsRhsEq)).trans hevRhs.symm)

private theorem dagDt_collapseTester_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {concl : TermId} (h : DagDtCoreOk d StepOp.dtCollapseTester.toUInt16 concl.toNat) :
    d.holdsNodeExt M concl.toNat VarEnv.empty := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases h with ⟨isNeg, testTid, gotC, tnr, anr, dtId, hpol, htnr, htar, htop, hsA1, hanr,
    hctor, hif⟩
  rcases holdsNodeExt_dtTester_iff hvt hsb M VarEnv.empty htnr htar htop with
    ⟨dtId', xVal, _, hsA1', hevX, hiffT⟩
  cases SmtSort.dt.inj (hsA1.symm.trans hsA1')
  rcases evalNodeExt?_dtTermCtor hvt hsb M VarEnv.empty hsA1 hctor with ⟨hcG, hrG, aG, hevG⟩
  rw [hevG, Option.some.injEq] at hevX
  cases eq_of_heq (Sigma.mk.inj hevX).2
  rcases hpol with ⟨rfl, htestEq⟩ | ⟨rfl, hu, _⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at hif
    rw [UInt32.ofNat_toNat] at htestEq; subst htestEq
    exact hiffT.mpr (hif.1 ▸ dtCollapseTester_pos_sound M hcG hrG aG)
  · simp only [↓reduceIte] at hif
    rcases hif with ⟨hne, dts, hdec, dw, hdw, hsid, ⟨cw1, hcw1, hcs1⟩, ⟨cw2, hcw2, hcs2⟩⟩
    subst hcs2
    rcases dtDeclWire_validated hvt hdec hdw with ⟨dtId2, hsortDw, hdMem, _⟩
    cases SmtSort.dt.inj (hsA1.symm.trans (by
      unfold DagView.nodeSortExt; simp only [hanr, ← hsid]; exact hsortDw))
    rw [(pureDag_unwrapNot_holds hctx hu).2.2.2.2, hiffT, ← hcs1]
    exact dtCollapseTester_neg_sound hdtAx hdMem (dtCtorDecl_mem hcw1) (dtCtorDecl_mem hcw2)
      (fun he => hne (hcs1 ▸ UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he))) hcG hrG aG

private theorem dagDt_consEq_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {concl : TermId} (h : DagDtCoreOk d StepOp.dtConsEq.toUInt16 concl.toNat) :
    d.holdsNodeExt M concl.toNat VarEnv.empty := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases h with ⟨l0, l1, testTid, tnr, enr, xnr, rnr, _, cw,
    hbin, hu0, _, htnr, htar, htop, henr, hear, heop, ha0Eq, hxnr,
    ⟨dts, hdec, dw, hdw, hsid, hcw, hcwSym, _⟩, hrnr, hcase⟩
  rcases dtDeclWire_validated hvt hdec hdw with ⟨dtId, hsortDw, hdMem, hctorKind⟩
  have hsX : d.nodeSortExt tnr.a1.toNat = .dt dtId := by
    unfold DagView.nodeSortExt; simp only [hxnr, ← hsid]; exact hsortDw
  have hor := (pureDag_binChildren_bool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbin).2.2.2.2.2.2
  have hnot := (pureDag_unwrapNot_holds hctx hu0).2.2.2.2
  rcases holdsNodeExt_dtTester_iff hvt hsb M VarEnv.empty htnr htar htop with
    ⟨dtId', xVal, _, hsX', hevX, hiffT⟩
  cases SmtSort.dt.inj (hsX.symm.trans hsX')
  rcases holdsNodeExt_eq_iff hvt hsb M VarEnv.empty henr hear heop with ⟨_, _, hsLR, hiffE⟩
  rw [ha0Eq] at hsLR hiffE
  have hsRhs : d.nodeSortExt enr.a1.toNat = .dt dtId := hsLR.symm.trans hsX
  cases Classical.em (d.holdsNodeExt M testTid.toNat VarEnv.empty) with
  | inr hnt => exact hor.mpr (Or.inl (hnot.mpr hnt))
  | inl ht =>
    apply hor.mpr; apply Or.inr; apply hiffE.mpr
    have hcMem := dtCtorDecl_mem hcw
    rcases dtConsEq_sound hdtAx
      (d := { dtId := dtId, ctors := dw.ctors.toList.map fun c =>
        { ctorSym := c.ctorSym.toNat, selSyms := c.selSyms.toList.map UInt32.toNat } })
      (c := { ctorSym := cw.ctorSym.toNat, selSyms := cw.selSyms.toList.map UInt32.toNat })
      (hcwSym ▸ hiffT.mp ht) with ⟨hcOrig, hretOrig, origArgs, hxOrig⟩
    subst hxOrig
    rcases hcase with ⟨_, hrar, hrop, hra0, _⟩ | ⟨_, hrar, hrop, hrlen, hrp0, hallJ⟩
    · have hra0C : rnr.a0 = cw.ctorSym := hra0.trans hcwSym.symm
      rcases evalNodeExt?_symRef_nonVar hvt M VarEnv.empty hrnr hrar hrop
        (fun sym hsym => by rw [hra0C] at hsym; rw [hctorKind cw hcw sym hsym]; decide) with
        ⟨hcR, hretR, hdomR, hevR⟩
      revert hcR hretR hdomR hevR; rw [hra0C]; intro hcR hretR hdomR hevR
      cases Subsingleton.elim hcR hcOrig
      have horigEq : origArgs = hdomR ▸ ArgsVal.nil :=
        argsVal_ext _ _ fun ⟨_, hidx⟩ => by rw [hdomR] at hidx; cases hidx
      rw [hevX, hevR, horigEq]; exact congrArg some (sigma_cast_trans hretR hsRhs _).symm
    · rw [← hcwSym] at hrp0
      rcases evalNodeExt?_symApp_spec hvt hsb M VarEnv.empty hrnr hrar hrop hrp0 with
        ⟨hcR, hretR, hlenR, rhsArgs, hevR, hgetR⟩
      cases Subsingleton.elim hcR hcOrig
      have hszEq : cw.selSyms.size = rnr.a1.toNat - 1 := by
        rw [hrlen, Nat.add_sub_cancel]
      have hargsEq : rhsArgs = origArgs := argsVal_ext _ _ fun ⟨j, hj⟩ => by
        have hjR : j < rnr.a1.toNat - 1 := hlenR ▸ hj
        have hjS : j < cw.selSyms.size := hszEq.symm ▸ hjR
        rcases hallJ j hjS with ⟨argJ, jnr, hargJP, hjnr, hjar, hjop, hj2, hjselP, hjscrP⟩
        rcases hgetR j hjR with ⟨aidJ, haidJ, haidLt, hevAidJ⟩
        rw [hargJP, Option.some.injEq] at haidJ; subst haidJ
        have hsArgJ : d.nodeSortExt argJ.toNat =
            (d.sigExt.funs.get ⟨cw.ctorSym.toNat, hcOrig⟩).args.get ⟨j, hj⟩ := by
          rw [(evalNodeExt?_some_of_validate hvt hsb M (Nat.lt_trans haidLt (nodeRec?_some_lt hrnr))
            VarEnv.empty).2] at hevAidJ
          exact (Sigma.mk.inj (Option.some.inj hevAidJ)).1
        have hselMem : (cw.selSyms.toList.map UInt32.toNat)[j]? =
            some (cw.selSyms[j]'hjS).toNat := by
          rw [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem hjS]; rfl
        have hevSelJ := evalNodeExt?_selApp_on_ctor hvt hsb M VarEnv.empty hdtAx hdMem hcMem
          origArgs ⟨j, hj⟩ hselMem hjnr hjar hjop hj2
          (by rwa [Array.getElem?_eq_getElem hjS] at hjselP) hjscrP hevX hsArgJ
        rw [hevSelJ] at hevAidJ
        exact (eq_of_heq (Sigma.mk.inj (Option.some.inj hevAidJ)).2).symm
      rw [hevX, hevR, hargsEq]; exact congrArg some (sigma_cast_trans hretR hsRhs _).symm

private theorem dagDtCoreOk_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {opc : UInt16} {concl : TermId} (h : DagDtCoreOk d opc concl.toNat) :
    d.holdsTermExt M concl := by
  unfold DagView.holdsTermExt
  cases hopc : StepOp.ofUInt16? opc with
  | none => unfold DagDtCoreOk at h; rw [hopc] at h; exact h.elim
  | some op =>
    rw [(StepOp.toUInt16_of_ofUInt16? hopc).symm] at h
    refine StepOpTag.casesOn (motive := fun (op : StepOp) =>
      DagDtCoreOk d op.toUInt16 concl.toNat → d.holdsNodeExt M concl.toNat VarEnv.empty) op
      (fun s hi lo => ?_) (fun s lo => ?_) (fun h => h.elim) h
    · cases s
      · intro h; unfold DagDtCoreOk at h; rw [StepOp.ofUInt16?_toUInt16] at h; exact h.elim
      · cases hi <;>
          try (intro h; unfold DagDtCoreOk at h; rw [StepOp.ofUInt16?_toUInt16] at h; exact h.elim)
        cases lo <;> try exact False.elim
        · exact dagDt_injective_sound hvt hsb M hdtAx
        · exact dagDt_clash_sound hvt hsb M hdtAx
    · cases s
      · cases lo <;> try exact False.elim
        · exact dagDt_collapseSelector_sound hvt hsb M hdtAx
        · exact dagDt_collapseTester_sound hvt hsb M hdtAx
        · exact dagDt_consEq_sound hvt hsb M hdtAx
      · intro h; unfold DagDtCoreOk at h; rw [StepOp.ofUInt16?_toUInt16] at h; exact h.elim

private theorem dtSubtermChain_snoc {sig : Sig} {M : Model sig} {dts : List DtDecl}
    {x y z : Σ id : Nat, M.D id} (h1 : DtSubtermChain M dts x y)
    (h2 : DtDirectSubterm M dts y z) : DtSubtermChain M dts x z := by
  induction h1 with
  | single hxy => exact .step hxy (.single h2)
  | step hxu _ ih => exact .step hxu (ih h2)

private theorem dagDtDirectSub_step
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    {subTid parTid : UInt32} (h : DagDtDirectSub d subTid parTid) :
    ∃ (dtS dtP : Nat) (xs : M.D dtS) (xp : M.D dtP),
      d.evalNodeExt? M subTid.toNat VarEnv.empty = some ⟨.dt dtS, xs⟩ ∧
      d.evalNodeExt? M parTid.toNat VarEnv.empty = some ⟨.dt dtP, xp⟩ ∧
      DtDirectSubterm M (Wire.probToDtDecls d.prob) ⟨dtS, xs⟩ ⟨dtP, xp⟩ := by
  rcases h with ⟨pnr, dtSub, dtPar, _, k, csym, cw, hsubLt, _, hsSub, hsPar, hpnr,
    hpar, hpop, _, hp0, ⟨dts, hdec, dw, hdw, hsid, hcw, hcwSym, _⟩, hk1, hkLt, hpk⟩
  subst hcwSym
  rcases dtDeclWire_validated hvt hdec hdw with ⟨dtPar', hsortDw, hdMem, _⟩
  cases SmtSort.dt.inj (hsPar.symm.trans (by
    unfold DagView.nodeSortExt; simp only [hpnr, ← hsid]; exact hsortDw))
  rcases evalNodeExt?_symApp_spec hvt hsb M VarEnv.empty hpnr hpar hpop hp0 with
    ⟨hc, hret, hlenP, args, hevP, hget⟩
  have hkm1 : k - 1 < pnr.a1.toNat - 1 := nat_sub1_lt hk1 hkLt
  have hkDom : k - 1 < (d.sigExt.funs.get ⟨cw.ctorSym.toNat, hc⟩).args.length := hlenP.symm ▸ hkm1
  rcases hget (k - 1) hkm1 with ⟨aid, haid, _, hevA⟩
  rw [nat_add1_sub1 hk1, hpk, Option.some.injEq] at haid; subst haid
  rcases (evalNodeExt?_some_of_validate hvt hsb M hsubLt VarEnv.empty).1 with ⟨vs0, hevS0⟩
  let xs : M.D dtSub := castSortVal hsSub vs0
  have hevS : d.evalNodeExt? M subTid.toNat VarEnv.empty = some ⟨.dt dtSub, xs⟩ :=
    hevS0.trans (congrArg some (sigma_castSortVal_eq hsSub vs0))
  rw [hevS] at hevA
  have harg : (d.sigExt.funs.get ⟨cw.ctorSym.toNat, hc⟩).args.get ⟨k - 1, hkDom⟩ = .dt dtSub :=
    (Sigma.mk.inj (Option.some.inj hevA)).1.symm
  let xp : M.D dtPar := castSortVal (hret.trans hsPar) (M.symApply ⟨cw.ctorSym.toNat, hc⟩ args)
  exact ⟨dtSub, dtPar, xs, xp, hevS, hevP.trans (congrArg some (sigma_cast_trans hret hsPar _)),
    _, hdMem, rfl, _, dtCtorDecl_mem hcw, hc, hret.trans hsPar, args, ⟨k - 1, hkDom⟩, harg, rfl,
    castSortVal_of_dynEq (Option.some.inj hevA).symm harg⟩

private theorem dagDtCycleOk_sound
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {step : StepRec} {concl : TermId} (h : DagDtCycleOk d step concl.toNat) :
    d.holdsTermExt M concl := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases h with ⟨eqTid, enr, hu, _, her, hear, heop, hge2, harg0, hargLast, hsteps⟩
  have hchainAux : ∀ (n : Nat), 1 ≤ n → n < step.args.size →
      ∃ (t0 tn : UInt32) (dt0 dtn : Nat) (x0 : M.D dt0) (xn : M.D dtn),
        step.args[0]? = some t0 ∧ step.args[n]? = some tn ∧
        d.evalNodeExt? M t0.toNat VarEnv.empty = some ⟨.dt dt0, x0⟩ ∧
        d.evalNodeExt? M tn.toNat VarEnv.empty = some ⟨.dt dtn, xn⟩ ∧
        DtSubtermChain M (Wire.probToDtDecls d.prob) ⟨dt0, x0⟩ ⟨dtn, xn⟩ := by
    intro n; induction n with
    | zero => intro h1; cases h1
    | succ m ih =>
      intro _ hmLt
      rcases hsteps m hmLt with ⟨subM, parM, hsubGet, hparGet, hdir⟩
      rcases dagDtDirectSub_step hvt hsb M hdir with ⟨dtS, dtP, xs, xp, hevS, hevP, hdStep⟩
      cases m with
      | zero => exact ⟨subM, parM, dtS, dtP, xs, xp, hsubGet, hparGet, hevS, hevP, .single hdStep⟩
      | succ m' =>
        rcases ih (Nat.succ_le_succ (Nat.zero_le m')) (Nat.lt_trans (Nat.lt_succ_self _) hmLt) with
          ⟨t0, tm, dt0, dtm, x0, xm, ht0, htm, hev0, hevM, hch⟩
        rw [hsubGet, Option.some.injEq] at htm; subst htm
        rw [hevS, Option.some.injEq] at hevM
        cases SmtSort.dt.inj (Sigma.mk.inj hevM).1
        cases eq_of_heq (Sigma.mk.inj hevM).2
        exact ⟨t0, parM, dt0, dtP, x0, xp, ht0, hparGet, hev0, hevP, dtSubtermChain_snoc hch hdStep⟩
  have hge1 : 1 ≤ step.args.size - 1 := Nat.le_sub_of_add_le hge2
  have hltSz : step.args.size - 1 < step.args.size :=
    Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hge2) Nat.zero_lt_one
  rcases hchainAux (step.args.size - 1) hge1 hltSz with
    ⟨t0, tL, dt0, dtL, x0, xL, ht0, htL, hev0, hevL, hchain⟩
  rw [harg0, Option.some.injEq] at ht0; subst ht0
  rw [hargLast, Option.some.injEq] at htL; subst htL
  rcases holdsNodeExt_eq_iff hvt hsb M VarEnv.empty her hear heop with ⟨_, _, _, hiffE⟩
  apply (pureDag_unwrapNot_holds hctx hu).2.2.2.2.mpr; intro heqH
  have heqEv := hiffE.mp heqH; rw [hev0, hevL] at heqEv
  cases SmtSort.dt.inj (Sigma.mk.inj (Option.some.inj heqEv)).1
  exact dtCycle_sound hdtAx hchain (eq_of_heq (Sigma.mk.inj (Option.some.inj heqEv)).2)

end FullDtRules

/-! ## 2. Quantifier & Iterative Substitution Soundness (`0x00C0..0x00C2`) -/

private def bindVarList {R : Type} {U D : Nat → Type} (env : VarEnv R U D) :
    (vars : List (Nat × SmtSort)) → ArgsVal R U D (vars.map Prod.snd) → VarEnv R U D
  | [], .nil => env
  | (vid, σ) :: rest, .cons val xs => bindVarList (env.bind vid σ val) rest xs

private def argsValGetMap {R : Type} {U D : Nat → Type} :
    (vs : List (Nat × SmtSort)) → ArgsVal R U D (vs.map Prod.snd) →
      (k : Nat) → (hk : k < vs.length) → Value R U D (vs[k]'hk).2
  | _ :: _, .cons v _, 0, _ => v
  | _ :: rest, .cons _ xs, k + 1, hk => argsValGetMap rest xs k (Nat.lt_of_succ_lt_succ hk)

private theorem evalForallVars_inst {R : Type} {U D : Nat → Type} :
    ∀ (vars : List (Nat × SmtSort)) (k : VarEnv R U D → Prop) (env : VarEnv R U D)
      (args : ArgsVal R U D (vars.map Prod.snd)),
      evalForallVars vars k env → k (bindVarList env vars args)
  | [], _, _, .nil, h => h
  | (_, _) :: rest, k, _, .cons v xs, h => evalForallVars_inst rest k _ xs (h v)

private theorem evalExistsVars_intro {R : Type} {U D : Nat → Type} :
    ∀ (vars : List (Nat × SmtSort)) (k : VarEnv R U D → Prop) (env : VarEnv R U D)
      (args : ArgsVal R U D (vars.map Prod.snd)),
      k (bindVarList env vars args) → evalExistsVars vars k env
  | [], _, _, .nil, h => h
  | (_, _) :: rest, k, _, .cons v xs, h => ⟨v, evalExistsVars_intro rest k _ xs h⟩

private theorem bindVarList_not_mem {R : Type} {U D : Nat → Type} :
    ∀ (vars : List (Nat × SmtSort)) (args : ArgsVal R U D (vars.map Prod.snd))
      (env : VarEnv R U D) (v : Nat) (σ : SmtSort),
      (∀ p ∈ vars, p.1 ≠ v) → bindVarList env vars args v σ = env v σ
  | [], .nil, _, _, _, _ => rfl
  | (v0, σ0) :: rest, .cons val xs, env, v, σ, hnot => by
    change bindVarList (env.bind v0 σ0 val) rest xs v σ = env v σ
    rw [bindVarList_not_mem rest xs _ v σ (fun p hp => hnot p (List.mem_cons_of_mem _ hp))]
    unfold VarEnv.bind
    simp [beq_false_of_ne (Ne.symm (hnot (v0, σ0) List.mem_cons_self))]

private theorem bindVarList_get {R : Type} {U D : Nat → Type} :
    ∀ (vars : List (Nat × SmtSort)) (args : ArgsVal R U D (vars.map Prod.snd))
      (env : VarEnv R U D), (vars.map Prod.fst).Nodup →
      ∀ (k : Nat) (hk : k < vars.length),
        bindVarList env vars args vars[k].1 vars[k].2 = some (argsValGetMap vars args k hk)
  | [], .nil, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | (v0, σ0) :: rest, .cons val xs, env, hnd, 0, _ => by
    rcases List.nodup_cons.mp hnd with ⟨hnotMem, _⟩
    change bindVarList (env.bind v0 σ0 val) rest xs v0 σ0 = some val
    rw [bindVarList_not_mem rest xs (env.bind v0 σ0 val) v0 σ0
      (fun p hp he => hnotMem (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))]
    unfold VarEnv.bind; simp
  | (v0, σ0) :: rest, .cons val xs, env, hnd, k + 1, hk =>
    bindVarList_get rest xs (env.bind v0 σ0 val) (List.nodup_cons.mp hnd).2 k
      (Nat.lt_of_succ_lt_succ hk)

private theorem evalBoundedList?_congr {R : Type} {U D : Nat → Type}
    {i₁ i₂ : Nat} {f₁ : (y : Nat) → y < i₁ → Option (DynVal R U D)}
    {f₂ : (y : Nat) → y < i₂ → Option (DynVal R U D)} :
    ∀ {bs₁ : List { c : Nat // c < i₁ }} {bs₂ : List { c : Nat // c < i₂ }}
      (hlen : bs₁.length = bs₂.length),
      (∀ k (hk : k < bs₁.length),
        f₁ (bs₁[k]'hk).1 (bs₁[k]'hk).2 = f₂ (bs₂[k]'(hlen ▸ hk)).1 (bs₂[k]'(hlen ▸ hk)).2) →
      evalBoundedList? f₁ bs₁ = evalBoundedList? f₂ bs₂
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => nomatch hlen
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, _ :: _, hlen, heq => by
    have h0 := heq 0 (Nat.zero_lt_succ _)
    have htl := evalBoundedList?_congr (Nat.succ.inj hlen)
      (fun k hk => heq (k + 1) (Nat.succ_lt_succ hk))
    simp only [evalBoundedList?, List.getElem_cons_zero] at h0 ⊢; rw [h0, htl]

private theorem substLookup?_some_inv {bvars : List (Nat × Nat)} {symId w : Nat}
    (h : substLookup? bvars symId = some w) :
    ∃ k, ∃ hk : k < bvars.length, (bvars[k]'hk) = (symId, w) := by
  unfold substLookup? at h
  cases hf : bvars.find? (fun p => p.1 == symId) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h; simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp1 := beq_iff_eq.mp (List.find?_some (p := fun q : Nat × Nat => q.1 == symId) hf)
    rcases p with ⟨p1, p2⟩; dsimp only at hp1 h; subst hp1; subst h
    exact List.mem_iff_getElem.mp hm

private theorem substLookup?_none_inv {bvars : List (Nat × Nat)} {symId : Nat}
    (h : substLookup? bvars symId = none) :
    ∀ k (hk : k < bvars.length), (bvars[k]'hk).1 ≠ symId := by
  unfold substLookup? at h; simp only [Option.map_eq_none_iff] at h
  intro k hk heq
  exact List.find?_eq_none.mp h (bvars[k]'hk) (List.getElem_mem hk) (beq_iff_eq.mpr heq)

section FullQuantRules
variable {d : DagView} {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
  {allNodes : Array ValidNodeInfo}

private theorem evalNodeExt?_of_natLitAt? (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {c k : Nat} (hk : d.natLitAt? c = some k) :
    d.evalNodeExt? M c env = some ⟨.int, (k : Int)⟩ := by
  unfold DagView.natLitAt? at hk
  cases hr : d.nodeRec? c with
  | none => rw [hr] at hk; cases hk
  | some r =>
    rw [hr] at hk; dsimp only [Bind.bind, Option.bind] at hk
    cases h1 : (r.ar != .literal || r.op != NodeOp.intPos.toUInt16) with
    | true => rw [h1] at hk; cases hk
    | false =>
      rw [h1] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
      simp only [Bool.or_eq_false_iff] at h1
      have har : r.ar = .literal := by
        cases har' : r.ar <;> first | rfl | (rw [har'] at h1; cases h1.1)
      have hop : r.op = NodeOp.intPos.toUInt16 :=
        Classical.byContradiction fun h => Bool.false_ne_true (h1.2.symm.trans (bne_iff_ne.mpr h))
      cases h2 : (d.sortOf r.sortId.toNat != .int ||
          decide (r.a0.toNat + r.a1.toNat > (d.litsForNode c).size)) with
      | true => rw [h2] at hk; cases hk
      | false =>
        rw [h2] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
        cases hl : extractLitLimbs? (d.litsForNode c) r.a0.toNat r.a1.toNat with
        | none => rw [hl] at hk; cases hk
        | some limbs =>
          rw [hl] at hk; dsimp only [Bind.bind, Option.bind] at hk
          cases hnz : nonZeroTopLimbB limbs with
          | false => rw [hnz] at hk; cases hk
          | true =>
            rw [hnz] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
            rw [evalNodeExt?_eq d M c env]; unfold evalDagStepExt?
            simp [hr, hop, NodeOp.ofUInt16?_toUInt16, har, hl, hk]

private theorem evalDagPureOp?_congr_of_ne_none (M : Model d.sigExt)
    (env₁ env₂ : VarEnv M.R M.U M.D) {op : NodeOp} {declSort : SmtSort}
    {csU csW : List Nat} {vals : List (DynVal M.R M.U M.D)}
    (hU : evalDagPureOp? d M op declSort csU vals ≠ none)
    (hW : evalDagPureOp? d M op declSort csW vals ≠ none)
    (hlen : csU.length = csW.length)
    (hchEv : ∀ k (hk : k < csU.length),
      d.evalNodeExt? M (csU[k]'hk) env₁ = d.evalNodeExt? M (csW[k]'(hlen ▸ hk)) env₂) :
    evalDagPureOp? d M op declSort csU vals = evalDagPureOp? d M op declSort csW vals := by
  have natEq {cU cW kU kW : Nat} (hnU : d.natLitAt? cU = some kU) (hnW : d.natLitAt? cW = some kW)
      (hev : d.evalNodeExt? M cU env₁ = d.evalNodeExt? M cW env₂) : kU = kW := by
    rw [evalNodeExt?_of_natLitAt? M env₁ hnU, evalNodeExt?_of_natLitAt? M env₂ hnW] at hev
    exact Int.ofNat.inj (eq_of_heq (Sigma.mk.inj (Option.some.inj hev)).2)
  have hNatBind {u0 w0 : Nat} {α : Type} (f : Nat → Option α)
      (hU0 : Option.bind (d.natLitAt? u0) f ≠ none) (hW0 : Option.bind (d.natLitAt? w0) f ≠ none)
      (hev : d.evalNodeExt? M u0 env₁ = d.evalNodeExt? M w0 env₂) :
      Option.bind (d.natLitAt? u0) f = Option.bind (d.natLitAt? w0) f := by
    cases hnu : d.natLitAt? u0 with
    | none => rw [hnu] at hU0; exact (hU0 rfl).elim
    | some kU =>
      cases hnw : d.natLitAt? w0 with
      | none => rw [hnw] at hW0; exact (hW0 rfl).elim
      | some kW => rw [natEq hnu hnw hev]
  have hBin5 (op' : NodeOp)
      (hop' : op' = .bvZeroExtend ∨ op' = .bvSignExtend ∨ op' = .bvRepeat ∨
        op' = .bvRotateLeft ∨ op' = .bvRotateRight)
      (hU' : evalDagPureOp? d M op' declSort csU vals ≠ none)
      (hW' : evalDagPureOp? d M op' declSort csW vals ≠ none) :
      evalDagPureOp? d M op' declSort csU vals = evalDagPureOp? d M op' declSort csW vals := by
    rcases csU with _ | ⟨u0, _ | ⟨u1, _ | ⟨_, _⟩⟩⟩ <;>
      try (rcases hop' with rfl | rfl | rfl | rfl | rfl <;> exact (hU' rfl).elim)
    rcases csW with _ | ⟨w0, _ | ⟨w1, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hlen)
    rcases vals with _ | ⟨_, _ | ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | _, x⟩, _ | ⟨_, _⟩⟩⟩ <;>
      try (rcases hop' with rfl | rfl | rfl | rfl | rfl <;> exact (hU' rfl).elim)
    rcases hop' with rfl | rfl | rfl | rfl | rfl <;>
      exact hNatBind _ hU' hW' (hchEv 0 (Nat.zero_lt_succ _))
  refine NodeOpTag.casesOn (motive := fun (op : NodeOp) =>
    evalDagPureOp? d M op declSort csU vals ≠ none →
    evalDagPureOp? d M op declSort csW vals ≠ none →
    evalDagPureOp? d M op declSort csU vals = evalDagPureOp? d M op declSort csW vals) op
    (fun s hi lo => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hU hW
  cases s
  · intro _ _; rfl
  · cases hi <;> try (intro _ _; rfl)
    · cases lo <;> try (intro _ _; rfl)
      · intro hU' hW'
        rcases csU with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨_, _⟩⟩⟩⟩ <;> try exact (hU' rfl).elim
        rcases csW with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨_, _⟩⟩⟩⟩ <;> try (simp at hlen)
        rcases vals with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | _, x2⟩, _ | ⟨_, _⟩⟩⟩⟩
          <;> try exact (hU' rfl).elim
        change (Option.bind (d.natLitAt? u0) fun hi => Option.bind (d.natLitAt? u1) fun lo =>
          some (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x2⟩ : DynVal M.R M.U M.D)) ≠ none at hU'
        change (Option.bind (d.natLitAt? w0) fun hi => Option.bind (d.natLitAt? w1) fun lo =>
          some (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x2⟩ : DynVal M.R M.U M.D)) ≠ none at hW'
        change (Option.bind (d.natLitAt? u0) fun hi => Option.bind (d.natLitAt? u1) fun lo =>
          some (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x2⟩ : DynVal M.R M.U M.D)) =
          (Option.bind (d.natLitAt? w0) fun hi => Option.bind (d.natLitAt? w1) fun lo =>
          some (⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x2⟩ : DynVal M.R M.U M.D))
        cases hnu0 : d.natLitAt? u0 with
        | none => rw [hnu0] at hU'; exact (hU' rfl).elim
        | some hiU =>
          rw [hnu0] at hU'; cases hnu1 : d.natLitAt? u1 with
          | none => rw [hnu1] at hU'; exact (hU' rfl).elim
          | some loU =>
            cases hnw0 : d.natLitAt? w0 with
            | none => rw [hnw0] at hW'; exact (hW' rfl).elim
            | some hiW =>
              rw [hnw0] at hW'; cases hnw1 : d.natLitAt? w1 with
              | none => rw [hnw1] at hW'; exact (hW' rfl).elim
              | some loW =>
                rw [natEq hnu0 hnw0 (hchEv 0 (Nat.zero_lt_succ _)),
                  natEq hnu1 hnw1 (hchEv 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)))]
      · exact hBin5 .bvZeroExtend (Or.inl rfl)
      · exact hBin5 .bvSignExtend (Or.inr (Or.inl rfl))
    · cases lo <;> try (intro _ _; rfl)
      · exact hBin5 .bvRepeat (Or.inr (Or.inr (Or.inl rfl)))
      · exact hBin5 .bvRotateLeft (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact hBin5 .bvRotateRight (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · cases lo <;> try (intro _ _; rfl)
      intro hU' hW'
      rcases csU with _ | ⟨u0, _ | ⟨u1, _ | ⟨_, _⟩⟩⟩ <;> try exact (hU' rfl).elim
      rcases csW with _ | ⟨w0, _ | ⟨w1, _ | ⟨_, _⟩⟩⟩ <;> try (simp at hlen)
      rcases vals with _ | ⟨_, _ | ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | _, n⟩, _ | ⟨_, _⟩⟩⟩ <;>
        try exact (hU' rfl).elim
      exact hNatBind _ hU' hW' (hchEv 0 (Nat.zero_lt_succ _))

private theorem symRec?_some_lt {symId : Nat} {sym : SymRec}
    (hsr : d.symRec? symId = some sym) : symId < d.nSyms := by
  unfold DagView.symRec? at hsr
  by_cases hp : symId < d.prob.syms.size
  · exact Nat.lt_add_right _ hp
  · simp only [hp, ↓reduceDIte] at hsr
    by_cases hc : symId - d.prob.syms.size < d.cert.symsX.size
    · exact Nat.add_sub_of_le (Nat.le_of_not_lt hp) ▸ Nat.add_lt_add_left hc d.prob.syms.size
    · simp only [hc, ↓reduceDIte] at hsr; cases hsr

private theorem varSym_eval_step
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {u : Nat} {unr : NodeRec} (huRec : d.nodeRec? u = some unr)
    (hVar : dagIsVarSymNodeB d u = true) :
    ∃ sym : SymRec,
      d.symRec? unr.a0.toNat = some sym ∧ sym.kind = .varSym ∧
      d.nodeSortExt u = d.sortOfExt sym.retSort.toNat ∧
      d.evalNodeExt? M u env =
        some ⟨d.nodeSortExt u,
          (env unr.a0.toNat (d.nodeSortExt u)).getD (M.defaultVal (d.nodeSortExt u))⟩ := by
  unfold dagIsVarSymNodeB at hVar; simp only [huRec] at hVar
  by_cases hcnd : (unr.ar == .symRef && unr.op == NodeOp.symRef.toUInt16 && unr.a1 == 0) = true
  · simp only [hcnd, ↓reduceIte] at hVar
    cases hsr : d.symRec? unr.a0.toNat with
    | none => rw [hsr] at hVar; cases hVar
    | some sym =>
      rw [hsr] at hVar; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
      have harU := (arityCode_beq_iff _ _).mp hcnd.1.1
      have hsymKind := (symKind_beq_iff _ _).mp hVar
      have hSym := symRec?_some_lt hsr
      rcases allSyms_full_spec hvt hSym with ⟨sym', hsym', _, _, hvar0, _⟩
      cases Option.some.inj (hsr.symm.trans hsym')
      have har0 := hvar0 hsymKind
      have hsbEq := d.strictBinders_node hsb huRec harU hsr hsymKind
      refine ⟨sym, rfl, hsymKind, by unfold DagView.nodeSortExt; simp [huRec, hsbEq], ?_⟩
      rw [evalNodeExt?_eq d M u env]; unfold evalDagStepExt?
      simp only [huRec, hcnd.1.2, NodeOp.ofUInt16?_toUInt16, harU, hcnd.2,
        Bool.false_eq_true, ↓reduceIte, hSym, ↓reduceDIte, hsr, har0,
        show ((0 : UInt32) != 0) = false by decide, hsymKind,
        show (SymKind.varSym == .varSym) = true from rfl, Bind.bind, Option.bind]; rfl
  · simp only [hcnd] at hVar; cases hVar

private instance : LawfulBEq NodeOp where
  eq_of_beq {a b} h :=
    (NodeOp.ofNat_ctorIdx a).symm.trans
      ((congrArg NodeOp.ofNat (_root_.of_decide_eq_true h)).trans (NodeOp.ofNat_ctorIdx b))
  rfl {a} := by change decide (a.ctorIdx = a.ctorIdx) = true; simp

private theorem extractPoolChildren?_of_extractBoundedPoolChildren?
    (pool : Array UInt32) (bound : Nat) :
    ∀ (off cnt : Nat) (bcs : List { c : Nat // c < bound }),
      extractBoundedPoolChildren? pool bound off cnt = some bcs →
      ∃ cs : List Nat, extractPoolChildren? pool bound off cnt = some cs ∧ bcs.map Subtype.val = cs
  | _, 0, _, h => by cases Option.some.inj h; exact ⟨[], rfl, rfl⟩
  | off, cnt + 1, _, h => by
    unfold extractBoundedPoolChildren? at h
    by_cases hoff : off < pool.size; rotate_left; · simp only [hoff, ↓reduceDIte] at h; cases h
    simp only [hoff, ↓reduceDIte] at h
    by_cases hlt : pool[off].toNat < bound; rotate_left
    · simp only [hlt, ↓reduceDIte] at h; cases h
    simp only [hlt, ↓reduceDIte] at h
    cases hrec : extractBoundedPoolChildren? pool bound (off + 1) cnt with
    | none => rw [hrec] at h; cases h
    | some rest =>
      rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
      rcases extractPoolChildren?_of_extractBoundedPoolChildren? pool bound (off + 1) cnt rest hrec
        with ⟨cs, ih, hmap⟩
      exact ⟨pool[off].toNat :: cs,
        by unfold extractPoolChildren?; simp [hoff, hlt, ih], by simp [hmap]⟩

private theorem evalVar_bind_sigma_eq {sig : Sig} {M : Model sig}
    {env : VarEnv M.R M.U M.D} {vid₁ vid₂ : Nat} {σ₁ σ₂ : SmtSort} {x : M.Val σ₂}
    (hvid : vid₁ = vid₂) (hs : σ₁ = σ₂) (hbg : env vid₂ σ₂ = some x) :
    (⟨σ₁, (env vid₁ σ₁).getD (M.defaultVal σ₁)⟩ : DynVal M.R M.U M.D) = ⟨σ₂, x⟩ := by
  cases hvid; cases hs; rw [hbg]; rfl

private theorem bounded_pool_eval_congr (M : Model d.sigExt) (env₁ env₂ : VarEnv M.R M.U M.D)
    {u w offU offW cnt : Nat} {bU : List { c : Nat // c < u }} {bW : List { c : Nat // c < w }}
    (hbU : extractBoundedPoolChildren? (d.poolForNode u) u offU cnt = some bU)
    (hbW : extractBoundedPoolChildren? (d.poolForNode w) w offW cnt = some bW)
    (hch : ∀ k < cnt, ∀ cu cw,
      (d.poolForNode u)[offU + k]? = some cu → (d.poolForNode w)[offW + k]? = some cw →
      d.evalNodeExt? M cu.toNat env₁ = d.evalNodeExt? M cw.toNat env₂) :
    ∃ (hbLenU : bU.length = cnt) (hbLenW : bW.length = cnt),
      ∀ k (hk : k < bU.length),
        d.evalNodeExt? M (bU[k]'hk).1 env₁ =
          d.evalNodeExt? M (bW[k]'(hbLenW.symm ▸ hbLenU ▸ hk)).1 env₂ := by
  rcases extractPoolChildren?_of_extractBoundedPoolChildren? _ _ _ _ _ hbU with ⟨csU, hexU, hmapU⟩
  rcases extractPoolChildren?_of_extractBoundedPoolChildren? _ _ _ _ _ hbW with ⟨csW, hexW, hmapW⟩
  rcases extractPoolChildren?_map_range _ _ _ _ hexU with ⟨hclenU, _, hgetU, _⟩
  rcases extractPoolChildren?_map_range _ _ _ _ hexW with ⟨hclenW, _, hgetW, _⟩
  have hbLenU : bU.length = cnt := by rw [← List.length_map (f := Subtype.val), hmapU, hclenU]
  have hbLenW : bW.length = cnt := by rw [← List.length_map (f := Subtype.val), hmapW, hclenW]
  refine ⟨hbLenU, hbLenW, fun k hk => ?_⟩
  have hkN : k < cnt := hbLenU ▸ hk
  have hkW : k < bW.length := hbLenW.symm ▸ hkN
  rcases hgetU k hkN with ⟨cu, hcu, hcsu⟩
  rcases hgetW k hkN with ⟨cw, hcw, hcsw⟩
  have huK : (bU[k]'hk).1 = cu.toNat := by
    have h1 : (bU.map Subtype.val)[k]? = some (bU[k]'hk).1 := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl
    rw [hmapU] at h1; exact Option.some.inj (h1.symm.trans hcsu)
  have hwK : (bW[k]'hkW).1 = cw.toNat := by
    have h1 : (bW.map Subtype.val)[k]? = some (bW[k]'hkW).1 := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hkW]; rfl
    rw [hmapW] at h1; exact Option.some.inj (h1.symm.trans hcsw)
  rw [huK, hwK]; exact hch k hkN cu cw hcu hcw

private theorem dagSubstRel_eval_eq
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D)
    {vars : List (Nat × SmtSort)} {bvars : List (Nat × Nat)}
    {args : M.Args (vars.map Prod.snd)}
    (hlen : bvars.length = vars.length) (hndV : (vars.map Prod.fst).Nodup)
    (hbind : ∀ k (hk : k < vars.length),
      (bvars[k]'(hlen.symm ▸ hk)).1 = vars[k].1 ∧
      (∀ sym, d.symRec? vars[k].1 = some sym → vars[k].2 = d.sortOfExt sym.retSort.toNat) ∧
      d.evalNodeExt? M (bvars[k]'(hlen.symm ▸ hk)).2 env =
        some ⟨vars[k].2, argsValGetMap vars args k hk⟩)
    {u w : Nat} (hrel : DagSubstRel d bvars u w) :
    d.evalNodeExt? M u (bindVarList env vars args) = d.evalNodeExt? M w env := by
  let env' := bindVarList env vars args
  have hevNonNone (x : Nat) (hx : x < d.nNodes) (e : VarEnv M.R M.U M.D) :
      d.evalNodeExt? M x e ≠ none := by
    rw [(evalNodeExt?_some_of_validate hvt hsb M hx e).2]; simp
  induction hrel with
  | @varBound u w unr _ _ huRec hVar hBound =>
    rcases substLookup?_some_inv hBound with ⟨k, hkB, hbk⟩
    have hkV : k < vars.length := hlen ▸ hkB
    rcases hbind k hkV with ⟨hvidEq, hsortV, hwEv⟩
    rw [hbk] at hvidEq hwEv; dsimp only at hvidEq hwEv
    rcases varSym_eval_step hvt hsb M env' huRec hVar with ⟨sym, hsr, _, hsortU, hevU⟩
    rw [hevU, hwEv]
    exact congrArg some (evalVar_bind_sigma_eq hvidEq
      (hsortU.trans (hsortV sym (hvidEq ▸ hsr)).symm) (bindVarList_get vars args env hndV k hkV))
  | @varFree u unr _ huRec hVar hFree =>
    rcases varSym_eval_step hvt hsb M env' huRec hVar with ⟨_, _, _, _, hevU'⟩
    rcases varSym_eval_step hvt hsb M env huRec hVar with ⟨_, _, _, _, hevU⟩
    rw [hevU', hevU]; dsimp only [env']
    rw [bindVarList_not_mem vars args env unr.a0.toNat (d.nodeSortExt u)]
    intro p hp heq; rcases List.mem_iff_getElem.mp hp with ⟨k, hkV, rfl⟩
    exact substLookup?_none_inv hFree k (hlen.symm ▸ hkV) ((hbind k hkV).1.trans heq)
  | @leafSame u unr _ huRec hNotVar hAr =>
    rw [evalNodeExt?_eq d M u env', evalNodeExt?_eq d M u env]
    unfold evalDagStepExt?; rw [huRec]; dsimp only [Bind.bind, Option.bind]
    cases hop : NodeOp.ofUInt16? unr.op with
    | none => rfl
    | some op =>
      dsimp only; rcases hAr with har | har | har <;> rw [har]
      · by_cases hb : (op != .symRef || unr.a1 != 0) = true
        · simp [hb]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          by_cases hSym : unr.a0.toNat < d.nSyms
          · simp only [hSym, ↓reduceDIte]
            cases hsr : d.symRec? unr.a0.toNat with
            | none => rfl
            | some sym =>
              dsimp only
              have hnv : (sym.kind == .varSym) = false := by
                have hbF : (op != .symRef || unr.a1 != 0) = false := Bool.eq_false_iff.mpr hb
                simp only [Bool.or_eq_false_iff] at hbF
                have hopC : unr.op = NodeOp.symRef.toUInt16 := by
                  rw [← toUInt16_of_nodeOpOfUInt16? hop,
                    beq_iff_eq.mp (by simpa [bne] using hbF.1 : (op == .symRef) = true)]
                have ha10 : unr.a1 = 0 := Classical.byContradiction fun h =>
                  Bool.false_ne_true (hbF.2.symm.trans (bne_iff_ne.mpr h))
                unfold dagIsVarSymNodeB at hNotVar; rw [huRec] at hNotVar; dsimp only at hNotVar
                have hcndT : (unr.ar == .symRef && unr.op == NodeOp.symRef.toUInt16 &&
                    unr.a1 == 0) = true := by rw [har, hopC, ha10]; rfl
                rw [hcndT] at hNotVar; simp only [↓reduceIte, hsr] at hNotVar; exact hNotVar
              simp [hnv]
          · simp [hSym]
  | @inline1 u w unr wnr huLt hwLt huRec hwRec _ hAr hwAr hOp hSort _ _ ih =>
    have hU0 := hevNonNone u huLt env'; have hW0 := hevNonNone w hwLt env
    rw [evalNodeExt?_eq d M u env'] at hU0 ⊢; rw [evalNodeExt?_eq d M w env] at hW0 ⊢
    unfold evalDagStepExt? at hU0 hW0 ⊢; rw [huRec] at hU0 ⊢; rw [hwRec] at hW0 ⊢
    dsimp only [Bind.bind, Option.bind] at hU0 hW0 ⊢; rw [hOp] at hW0 ⊢
    cases hop : NodeOp.ofUInt16? unr.op with
    | none => rfl
    | some op =>
      rw [hop] at hU0 hW0; rw [hAr] at hU0 ⊢; rw [hwAr] at hW0 ⊢; dsimp only at hU0 hW0 ⊢
      by_cases hcU : unr.a0.toNat < u; rotate_left; · simp [hcU] at hU0
      by_cases hcW : wnr.a0.toNat < w; rotate_left; · simp [hcW] at hW0
      simp only [hcU, hcW, ↓reduceDIte] at hU0 hW0 ⊢; rw [ih] at hU0 ⊢
      cases hv0 : d.evalNodeExt? M wnr.a0.toNat env with
      | none => rfl
      | some v0 =>
        rw [hv0] at hU0 hW0; dsimp only at hU0 hW0 ⊢; rw [hSort] at hW0 ⊢
        exact evalDagPureOp?_congr_of_ne_none M env' env hU0 hW0 rfl
          (fun k hk => by cases Nat.lt_one_iff.mp hk; exact ih)
  | @dtTester u w unr wnr huLt hwLt huRec hwRec _ hAr hwAr hTester hOp _ hCtor _ ih =>
    have hU0 := hevNonNone u huLt env'; have hW0 := hevNonNone w hwLt env
    rw [evalNodeExt?_eq d M u env'] at hU0 ⊢; rw [evalNodeExt?_eq d M w env] at hW0 ⊢
    unfold evalDagStepExt? at hU0 hW0 ⊢; rw [huRec] at hU0 ⊢; rw [hwRec] at hW0 ⊢
    dsimp only [Bind.bind, Option.bind] at hU0 hW0 ⊢
    rw [hTester, NodeOp.ofUInt16?_toUInt16, hAr] at hU0 ⊢
    rw [hOp, hTester, NodeOp.ofUInt16?_toUInt16, hwAr] at hW0 ⊢; dsimp only at hU0 hW0 ⊢
    simp only [show (NodeOp.dtTester == .dtTester) = true from rfl, ↓reduceIte] at hU0 hW0 ⊢
    by_cases hsU : unr.a1.toNat < u; rotate_left; · simp [hsU] at hU0
    by_cases hsW : wnr.a1.toNat < w; rotate_left; · simp [hsW] at hW0
    simp only [hsU, hsW, ↓reduceDIte, hCtor]; rw [ih]
  | @inline2 u w unr wnr huLt hwLt huRec hwRec _ hAr hwAr hNotT hOp hSort _ _ ih0 ih1 =>
    have hU0 := hevNonNone u huLt env'; have hW0 := hevNonNone w hwLt env
    rw [evalNodeExt?_eq d M u env'] at hU0 ⊢; rw [evalNodeExt?_eq d M w env] at hW0 ⊢
    unfold evalDagStepExt? at hU0 hW0 ⊢; rw [huRec] at hU0 ⊢; rw [hwRec] at hW0 ⊢
    dsimp only [Bind.bind, Option.bind] at hU0 hW0 ⊢; rw [hOp] at hW0 ⊢
    cases hop : NodeOp.ofUInt16? unr.op with
    | none => rfl
    | some op =>
      have hnoTB : (op == .dtTester) = false :=
        beq_false_of_ne fun h => hNotT (by rw [← toUInt16_of_nodeOpOfUInt16? hop, h])
      rw [hop] at hU0 hW0; rw [hAr] at hU0 ⊢; rw [hwAr] at hW0 ⊢; dsimp only at hU0 hW0 ⊢
      simp only [hnoTB, Bool.false_eq_true, ↓reduceIte] at hU0 hW0 ⊢
      by_cases hcU0 : unr.a0.toNat < u; rotate_left; · simp [hcU0] at hU0
      by_cases hcU1 : unr.a1.toNat < u; rotate_left; · simp [hcU0, hcU1] at hU0
      by_cases hcW0 : wnr.a0.toNat < w; rotate_left; · simp [hcW0] at hW0
      by_cases hcW1 : wnr.a1.toNat < w; rotate_left; · simp [hcW0, hcW1] at hW0
      simp only [hcU0, hcU1, hcW0, hcW1, ↓reduceDIte] at hU0 hW0 ⊢; rw [ih0, ih1] at hU0 ⊢
      cases hv0 : d.evalNodeExt? M wnr.a0.toNat env with
      | none => rfl
      | some _ =>
        rw [hv0] at hU0 hW0; cases hv1 : d.evalNodeExt? M wnr.a1.toNat env with
        | none => rfl
        | some _ =>
          rw [hv1] at hU0 hW0; dsimp only at hU0 hW0 ⊢; rw [hSort] at hW0 ⊢
          exact evalDagPureOp?_congr_of_ne_none M env' env hU0 hW0 rfl
            (fun k hk => by rcases nat_eq_zero_or_one hk with rfl | rfl; exact ih0; exact ih1)
  | @symApp u w unr wnr huLt hwLt huRec hwRec _ hAr hwAr hOp _ hA1 _ hSym _ _ ihArgs =>
    have hU0 := hevNonNone u huLt env'; have hW0 := hevNonNone w hwLt env
    rw [evalNodeExt?_eq d M u env'] at hU0 ⊢; rw [evalNodeExt?_eq d M w env] at hW0 ⊢
    unfold evalDagStepExt? at hU0 hW0 ⊢; rw [huRec] at hU0 ⊢; rw [hwRec] at hW0 ⊢
    dsimp only [Bind.bind, Option.bind] at hU0 hW0 ⊢
    rw [hAr] at hU0 ⊢; rw [hOp, hwAr, ← hA1] at hW0 ⊢
    cases hop : NodeOp.ofUInt16? unr.op with
    | none => rfl
    | some op =>
      rw [hop] at hU0 hW0; dsimp only at hU0 hW0 ⊢
      cases hbU : ((op != .symApp || decide (unr.a1.toNat < 2)) ||
          decide (unr.a0.toNat + unr.a1.toNat > (d.poolForNode u).size)) with
      | true => rw [hbU] at hU0; exact (hU0 rfl).elim
      | false =>
        cases hbW : ((op != .symApp || decide (unr.a1.toNat < 2)) ||
            decide (wnr.a0.toNat + unr.a1.toNat > (d.poolForNode w).size)) with
        | true => rw [hbW] at hW0; exact (hW0 rfl).elim
        | false =>
          rw [hbU] at hU0; rw [hbW] at hW0
          simp only [Bool.false_eq_true, ↓reduceIte] at hU0 hW0 ⊢
          by_cases hOffU : unr.a0.toNat < (d.poolForNode u).size; rotate_left; · simp [hOffU] at hU0
          by_cases hOffW : wnr.a0.toNat < (d.poolForNode w).size; rotate_left; · simp [hOffW] at hW0
          simp only [hOffU, hOffW, ↓reduceDIte] at hU0 hW0 ⊢
          have hsymIdEq : (d.poolForNode u)[unr.a0.toNat] = (d.poolForNode w)[wnr.a0.toNat] := by
            rw [Array.getElem?_eq_getElem hOffU, Array.getElem?_eq_getElem hOffW] at hSym
            exact Option.some.inj hSym
          by_cases hSymLt : (d.poolForNode w)[wnr.a0.toNat].toNat < d.nSyms; rotate_left
          · simp [hSymLt] at hW0
          have hSymLtU : (d.poolForNode u)[unr.a0.toNat].toNat < d.nSyms := hsymIdEq ▸ hSymLt
          simp only [hSymLtU, hSymLt, ↓reduceDIte] at hU0 hW0 ⊢
          cases hbUcs : extractBoundedPoolChildren? (d.poolForNode u) u
              (unr.a0.toNat + 1) (unr.a1.toNat - 1) with
          | none => rw [hbUcs] at hU0; exact (hU0 rfl).elim
          | some bArgsU =>
            cases hbWcs : extractBoundedPoolChildren? (d.poolForNode w) w
                (wnr.a0.toNat + 1) (unr.a1.toNat - 1) with
            | none => rw [hbWcs] at hW0; exact (hW0 rfl).elim
            | some bArgsW =>
              dsimp only
              rcases bounded_pool_eval_congr M env' env hbUcs hbWcs (fun k hkN cu cw hcu hcw =>
                ihArgs (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) (nat_lt_of_succ_lt_sub hkN) cu cw
                  (nat_add_succ_eq.symm ▸ hcu) (nat_add_succ_eq.symm ▸ hcw))
                with ⟨hbLenU, hbLenW, hchK⟩
              rw [evalBoundedList?_congr (f₁ := fun y _ => d.evalNodeExt? M y env')
                (f₂ := fun y _ => d.evalNodeExt? M y env) (bs₁ := bArgsU) (bs₂ := bArgsW)
                (hbLenU.trans hbLenW.symm) hchK]
              have hFinEq :
                  (⟨(d.poolForNode u)[unr.a0.toNat].toNat,
                      by rw [d.sigExt_funs_length]; exact hSymLtU⟩ : Fin d.sigExt.funs.length) =
                  ⟨(d.poolForNode w)[wnr.a0.toNat].toNat,
                      by rw [d.sigExt_funs_length]; exact hSymLt⟩ :=
                Fin.ext (congrArg UInt32.toNat hsymIdEq)
              rw [hFinEq]
  | @pooled u w unr wnr huLt hwLt huRec hwRec _ hAr hwAr hNotFa hNotEx hOp hSort hA1
      hUpdSym _ _ ihCh =>
    have hU0 := hevNonNone u huLt env'; have hW0 := hevNonNone w hwLt env
    rw [evalNodeExt?_eq d M u env'] at hU0 ⊢; rw [evalNodeExt?_eq d M w env] at hW0 ⊢
    unfold evalDagStepExt? at hU0 hW0 ⊢; rw [huRec] at hU0 ⊢; rw [hwRec] at hW0 ⊢
    dsimp only [Bind.bind, Option.bind] at hU0 hW0 ⊢
    rw [hAr] at hU0 ⊢; rw [hOp, hwAr, ← hA1] at hW0 ⊢
    cases hop : NodeOp.ofUInt16? unr.op with
    | none => rfl
    | some op =>
      have hopCode := toUInt16_of_nodeOpOfUInt16? hop
      rw [hop] at hU0 hW0; dsimp only at hU0 hW0 ⊢
      by_cases hdtU : op == .dtUpdater
      · have hopU : unr.op = NodeOp.dtUpdater.toUInt16 := by rw [← hopCode, beq_iff_eq.mp hdtU]
        have hopUB : (unr.op == NodeOp.dtUpdater.toUInt16) = true := beq_iff_eq.mpr hopU
        simp only [hdtU, ↓reduceIte] at hU0 hW0 ⊢
        cases hbU : (unr.a1.toNat != 3 ||
            decide (unr.a0.toNat + 3 > (d.poolForNode u).size)) with
        | true => rw [hbU] at hU0; exact (hU0 rfl).elim
        | false =>
          cases hbW : (unr.a1.toNat != 3 ||
              decide (wnr.a0.toNat + 3 > (d.poolForNode w).size)) with
          | true => rw [hbW] at hW0; exact (hW0 rfl).elim
          | false =>
            rw [hbU] at hU0; rw [hbW] at hW0
            simp only [Bool.false_eq_true, ↓reduceIte] at hU0 hW0 ⊢
            have ha1Eq3 : unr.a1.toNat = 3 := by
              simp only [Bool.or_eq_false_iff] at hbU
              exact Classical.byContradiction fun h =>
                Bool.false_ne_true (hbU.1.symm.trans (bne_iff_ne.mpr h))
            by_cases h0U : unr.a0.toNat + 2 < (d.poolForNode u).size; rotate_left
            · simp [h0U] at hU0
            by_cases h0W : wnr.a0.toNat + 2 < (d.poolForNode w).size; rotate_left
            · simp [h0W] at hW0
            simp only [h0U, h0W, ↓reduceDIte] at hU0 hW0 ⊢
            have h0U0 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h0U
            have h0W0 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h0W
            have h0U1 := Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) _) h0U
            have h0W1 := Nat.lt_trans (Nat.add_lt_add_left (by decide : 1 < 2) _) h0W
            have hsymEq : (d.poolForNode u)[unr.a0.toNat] = (d.poolForNode w)[wnr.a0.toNat] := by
              have hs := hUpdSym hopU
              rw [Array.getElem?_eq_getElem h0U0, Array.getElem?_eq_getElem h0W0] at hs
              exact Option.some.inj hs
            by_cases hSU : (d.poolForNode u)[unr.a0.toNat + 1].toNat < u; rotate_left
            · simp [hSU] at hU0
            by_cases hVU : (d.poolForNode u)[unr.a0.toNat + 2].toNat < u; rotate_left
            · simp [hSU, hVU] at hU0
            by_cases hSW : (d.poolForNode w)[wnr.a0.toNat + 1].toNat < w; rotate_left
            · simp [hSW] at hW0
            by_cases hVW : (d.poolForNode w)[wnr.a0.toNat + 2].toNat < w; rotate_left
            · simp [hSW, hVW] at hW0
            have ih1 := ihCh 1 (by simp [hopUB]) (ha1Eq3.symm ▸ (by decide : 1 < 3))
              ((d.poolForNode u)[unr.a0.toNat + 1]) ((d.poolForNode w)[wnr.a0.toNat + 1])
              (Array.getElem?_eq_getElem h0U1) (Array.getElem?_eq_getElem h0W1)
            have ih2 := ihCh 2 (by simp [hopUB]) (ha1Eq3.symm ▸ (by decide : 2 < 3))
              ((d.poolForNode u)[unr.a0.toNat + 2]) ((d.poolForNode w)[wnr.a0.toNat + 2])
              (Array.getElem?_eq_getElem h0U) (Array.getElem?_eq_getElem h0W)
            simp only [hSU, hVU, hSW, hVW, ↓reduceDIte, hsymEq, hSort]; rw [ih1, ih2]
      · have hopUF : (unr.op == NodeOp.dtUpdater.toUInt16) = false := by
          by_cases he : unr.op = NodeOp.dtUpdater.toUInt16
          · have : op = .dtUpdater := Option.some.inj (hop.symm.trans (by rw [he]; rfl))
            subst this; exact absurd rfl hdtU
          · exact beq_false_of_ne he
        have hnotQ : (op == .forallOp || op == .existsOp) = false := by
          rw [beq_false_of_ne fun h => hNotFa (by rw [← hopCode, h]),
              beq_false_of_ne fun h => hNotEx (by rw [← hopCode, h])]; rfl
        simp only [hdtU, Bool.false_eq_true, ↓reduceIte] at hU0 hW0 ⊢
        cases hbUcs : extractBoundedPoolChildren? (d.poolForNode u) u
            unr.a0.toNat unr.a1.toNat with
        | none => rw [hbUcs] at hU0; exact (hU0 rfl).elim
        | some bcsU =>
          rw [hbUcs] at hU0
          cases hbWcs : extractBoundedPoolChildren? (d.poolForNode w) w
              wnr.a0.toNat unr.a1.toNat with
          | none => rw [hbWcs] at hW0; exact (hW0 rfl).elim
          | some bcsW =>
            rw [hbWcs] at hW0; dsimp only at hU0 hW0 ⊢
            simp only [hnotQ, Bool.false_eq_true, ↓reduceIte] at hU0 hW0 ⊢
            rcases bounded_pool_eval_congr M env' env hbUcs hbWcs (fun k hkN cu cw hcu hcw =>
              ihCh k (by simp [hopUF]) hkN cu cw hcu hcw) with ⟨hbLenU, hbLenW, hchK⟩
            rw [evalBoundedList?_congr (f₁ := fun y _ => d.evalNodeExt? M y env')
              (f₂ := fun y _ => d.evalNodeExt? M y env) (hbLenU.trans hbLenW.symm) hchK] at hU0 ⊢
            cases hvals : evalBoundedList? (fun y _ => d.evalNodeExt? M y env) bcsW with
            | none => rfl
            | some vals =>
              rw [hvals] at hU0 hW0; dsimp only at hU0 hW0 ⊢; rw [hSort] at hW0 ⊢
              exact evalDagPureOp?_congr_of_ne_none M env' env hU0 hW0
                (by simp [hbLenU, hbLenW]) (fun k hk => by
                  simp only [List.length_map] at hk; simpa [List.getElem_map] using hchK k hk)

private theorem buildQuantSubstArgs
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt) (env : VarEnv M.R M.U M.D) :
    ∀ (vars : List (Nat × SmtSort)) (targs : List UInt32) (hlen : vars.length = targs.length),
      (∀ k (hk : k < vars.length),
        (targs[k]'(hlen ▸ hk)).toNat < d.nNodes ∧
        d.nodeSortExt (targs[k]'(hlen ▸ hk)).toNat = vars[k].2) →
      ∃ args : M.Args (vars.map Prod.snd),
        ∀ k (hk : k < vars.length),
          d.evalNodeExt? M (targs[k]'(hlen ▸ hk)).toNat env =
            some ⟨vars[k].2, argsValGetMap vars args k hk⟩
  | [], [], _, _ => ⟨.nil, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: _, [], hlen, _ => nomatch hlen
  | [], _ :: _, hlen, _ => nomatch hlen
  | (_, σ0) :: rest, t0 :: ts, hlen, hall => by
    rcases hall 0 (Nat.zero_lt_succ _) with ⟨ht0Lt, hs0⟩
    dsimp only [List.getElem_cons_zero] at ht0Lt hs0
    rcases (evalNodeExt?_some_of_validate hvt hsb M ht0Lt env).1 with ⟨x0, hev0⟩
    rcases buildQuantSubstArgs hvt hsb M env rest ts (Nat.succ.inj hlen)
      (fun k hk => hall (k + 1) (Nat.succ_lt_succ hk)) with ⟨xs, hxs⟩
    refine ⟨.cons (castSortVal hs0 x0) xs, fun k hk => ?_⟩
    cases k with
    | zero => exact hev0.trans (congrArg some (sigma_castSortVal_eq hs0 x0))
    | succ k' => exact hxs k' (Nat.lt_of_succ_lt_succ hk)

private theorem splitBoundedInitLast?_inv {i : Nat} :
    ∀ (bcs : List { c : Nat // c < i }), 2 ≤ bcs.length →
      ∃ (bVars : List { c : Nat // c < i }) (bBody : { c : Nat // c < i }),
        splitBoundedInitLast? bcs = some (bVars, bBody) ∧ bcs = bVars ++ [bBody]
  | [], h => by cases h
  | [_], h => by cases h with | step h' => cases h'
  | x :: y :: tl, _ => by
    cases tl with
    | nil => exact ⟨[x], y, rfl, rfl⟩
    | cons z zs =>
      rcases splitBoundedInitLast?_inv (y :: z :: zs)
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) with ⟨bVars, bBody, hs, heq⟩
      refine ⟨x :: bVars, bBody, ?_, by rw [heq]; rfl⟩
      change (match splitBoundedInitLast? (y :: z :: zs) with
        | some (init, last) => some (x :: init, last) | none => none) = _
      rw [hs]

private theorem resolveBinderVarsExt?_get
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) :
    ∀ (vs : List Nat),
      (∀ k (hk : k < vs.length), dagIsVarSymNodeB d (vs[k]'hk) = true) →
      ∃ vars : List (Nat × SmtSort),
        d.resolveBinderVarsExt? vs = some vars ∧
        ∃ hlen : vars.length = vs.length,
          ∀ k (hk : k < vars.length),
            ∃ vnr sym,
              d.nodeRec? (vs[k]'(hlen ▸ hk)) = some vnr ∧
              d.symRec? vnr.a0.toNat = some sym ∧
              vars[k] = (vnr.a0.toNat, d.nodeSortExt (vs[k]'(hlen ▸ hk))) ∧
              (∀ sym', d.symRec? vnr.a0.toNat = some sym' →
                d.nodeSortExt (vs[k]'(hlen ▸ hk)) = d.sortOfExt sym'.retSort.toNat)
  | [], _ => ⟨[], rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | v0 :: vrest, hall => by
    have hv0 := hall 0 (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at hv0; unfold dagIsVarSymNodeB at hv0
    cases hvr : d.nodeRec? v0 with
    | none => rw [hvr] at hv0; cases hv0
    | some vnr =>
      rw [hvr] at hv0; dsimp only at hv0
      by_cases hcnd : (vnr.ar == .symRef && vnr.op == NodeOp.symRef.toUInt16 && vnr.a1 == 0) = true
      · simp only [hcnd, ↓reduceIte] at hv0
        cases hsr : d.symRec? vnr.a0.toNat with
        | none => rw [hsr] at hv0; cases hv0
        | some sym =>
          rw [hsr] at hv0; simp only [Bool.and_eq_true, beq_iff_eq] at hcnd
          have harV := (arityCode_beq_iff _ _).mp hcnd.1.1
          have hsymKind := (symKind_beq_iff _ _).mp hv0
          rcases allSyms_full_spec hvt (symRec?_some_lt hsr) with ⟨sym', hsym', _, _, hvar0, _⟩
          cases Option.some.inj (hsr.symm.trans hsym')
          have har0 := hvar0 hsymKind
          have hsbEq := d.strictBinders_node hsb hvr harV hsr hsymKind
          have hpair : d.varBinderAtExt? v0 = some (vnr.a0.toNat, d.nodeSortExt v0) := by
            unfold DagView.varBinderAtExt? DagView.nodeSortExt
            simp only [hvr, harV, hcnd.1.2, hcnd.2,
              show ((ArityCode.symRef != .symRef ||
                NodeOp.symRef.toUInt16 != NodeOp.symRef.toUInt16) ||
                (0 : UInt32) != 0) = false by decide,
              Bool.false_eq_true, ↓reduceIte, hsr, hsymKind, har0, hsbEq,
              show (SymKind.varSym == .varSym) = true from rfl, beq_self_eq_true, Bool.and_self,
              Bind.bind, Option.bind]
          rcases resolveBinderVarsExt?_get hvt hsb vrest
            (fun k hk => hall (k + 1) (Nat.succ_lt_succ hk)) with ⟨restVars, hres, hlen, hget⟩
          refine ⟨(vnr.a0.toNat, d.nodeSortExt v0) :: restVars,
            by unfold DagView.resolveBinderVarsExt?; simp [hpair, hres],
            congrArg Nat.succ hlen, fun k hk => ?_⟩
          cases k with
          | zero =>
            exact ⟨vnr, sym, hvr, hsr, rfl, fun sym2 hsr2 => by
              cases Option.some.inj (hsr.symm.trans hsr2)
              unfold DagView.nodeSortExt; simp [hvr, hsbEq]⟩
          | succ k' => exact hget k' (Nat.lt_of_succ_lt_succ hk)
      · simp only [hcnd] at hv0; cases hv0

private theorem dagQuantSubstOk_eval
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    {qTid instTid : Nat} {targs : List UInt32} {qop : NodeOp}
    (hqop : qop = .forallOp ∨ qop = .existsOp)
    (hsub : DagQuantSubstOk d qTid instTid targs)
    (hqOpRec : ∀ qnr, d.nodeRec? qTid = some qnr → qnr.op = qop.toUInt16) :
    ∃ (bodyTid : UInt32) (vars : List (Nat × SmtSort)) (args : M.Args (vars.map Prod.snd)),
      bodyTid.toNat < d.nNodes ∧
      (d.holdsNodeExt M qTid VarEnv.empty ↔
        if qop == .forallOp then
          evalForallVars vars (fun env' => d.holdsNodeExt M bodyTid.toNat env') VarEnv.empty
        else
          evalExistsVars vars (fun env' => d.holdsNodeExt M bodyTid.toNat env') VarEnv.empty) ∧
      (d.holdsNodeExt M bodyTid.toNat (bindVarList VarEnv.empty vars args) ↔
        d.holdsNodeExt M instTid VarEnv.empty) := by
  rcases hsub with ⟨qnr, bodyTid, bvars, hqLt, _, hqr, hqar, hqge2,
    htLen, hbLen, hndB, hbodyP, hbinders, hsubstRel⟩
  have hopQ : NodeOp.ofUInt16? qnr.op = some qop := by
    rw [hqOpRec qnr hqr]; exact NodeOp.ofUInt16?_toUInt16 qop
  have hqNonNone : d.evalNodeExt? M qTid VarEnv.empty ≠ none := by
    rw [(evalNodeExt?_some_of_validate hvt hsb M hqLt VarEnv.empty).2]; simp
  rw [evalNodeExt?_eq d M qTid VarEnv.empty] at hqNonNone; unfold evalDagStepExt? at hqNonNone
  have hnotUpd : (qop == .dtUpdater) = false := by rcases hqop with rfl | rfl <;> rfl
  have hisQ : (qop == .forallOp || qop == .existsOp) = true := by rcases hqop with rfl | rfl <;> rfl
  rw [hqr] at hqNonNone; dsimp only [Bind.bind, Option.bind] at hqNonNone
  rw [hopQ, hqar] at hqNonNone; dsimp only at hqNonNone
  simp only [hnotUpd, Bool.false_eq_true, ↓reduceIte] at hqNonNone
  cases hbcs : extractBoundedPoolChildren? (d.poolForNode qTid) qTid
      qnr.a0.toNat qnr.a1.toNat with
  | none => rw [hbcs] at hqNonNone; exact (hqNonNone rfl).elim
  | some bcs =>
    rcases extractPoolChildren?_of_extractBoundedPoolChildren?
      (d.poolForNode qTid) qTid qnr.a0.toNat qnr.a1.toNat bcs hbcs with ⟨cs, hex, hmapB⟩
    rcases extractPoolChildren?_map_range (d.poolForNode qTid) qTid
      qnr.a1.toNat qnr.a0.toNat hex with ⟨hclen, _, hgetCs, _⟩
    have hbcsLen : bcs.length = qnr.a1.toNat := by
      rw [← List.length_map (f := Subtype.val), hmapB, hclen]
    rcases splitBoundedInitLast?_inv bcs (hbcsLen.symm ▸ hqge2) with ⟨bVars, bBody, hsplit, hbcsEq⟩
    have hbVarsLen : bVars.length = qnr.a1.toNat - 1 := by
      have h := congrArg List.length hbcsEq
      rw [hbcsLen, List.length_append, List.length_singleton] at h
      rw [h, Nat.add_sub_cancel]
    have hqPos : 0 < qnr.a1.toNat := Nat.lt_of_lt_of_le (by decide : 0 < 2) hqge2
    have hbBodyEq : bBody.1 = bodyTid.toNat := by
      rcases hgetCs (qnr.a1.toNat - 1) (Nat.sub_lt hqPos Nat.zero_lt_one) with ⟨ck, hck, hcsk⟩
      rw [hbodyP, Option.some.injEq] at hck; subst hck
      have h1 : (bcs.map Subtype.val)[qnr.a1.toNat - 1]? = some bBody.1 := by
        rw [hbcsEq, List.map_append, List.getElem?_append_right (by simp [hbVarsLen])]
        simp [hbVarsLen]
      rw [hmapB] at h1; exact Option.some.inj (h1.symm.trans hcsk)
    have hbVarAt (k : Nat) (hk : k < qnr.a1.toNat - 1) :
        ∃ vtid : UInt32, (d.poolForNode qTid)[qnr.a0.toNat + k]? = some vtid ∧
          ((bVars.map Subtype.val)[k]'(by simp [hbVarsLen]; exact hk)) = vtid.toNat := by
      rcases hbinders k hk with ⟨vtid, _, hvP, _⟩
      rcases hgetCs k (Nat.lt_of_lt_of_le hk (Nat.sub_le _ 1)) with ⟨ck, hck, hcsk⟩
      rw [hvP, Option.some.injEq] at hck; subst hck
      have h1 : (bcs.map Subtype.val)[k]? =
          some ((bVars.map Subtype.val)[k]'(by simp [hbVarsLen]; exact hk)) := by
        rw [hbcsEq, List.map_append, List.getElem?_append_left (by simp [hbVarsLen]; exact hk)]
        exact List.getElem?_eq_getElem _
      rw [hmapB] at h1; exact ⟨vtid, hvP, Option.some.inj (h1.symm.trans hcsk)⟩
    rcases resolveBinderVarsExt?_get hvt hsb (bVars.map Subtype.val)
      (fun k hk => by
        have hkN : k < qnr.a1.toNat - 1 := by simpa [hbVarsLen] using hk
        rcases hbVarAt k hkN with ⟨vtid, hvP, hvEq⟩
        rcases hbinders k hkN with ⟨vtid', _, hvP', _, hvarB, _⟩
        rw [hvP, Option.some.injEq] at hvP'; subst hvP'; rw [hvEq]; exact hvarB) with
      ⟨vars, hresVars, hvarsLen, hvarsGet⟩
    have hvarsLenNv : vars.length = qnr.a1.toNat - 1 := by simpa [hbVarsLen] using hvarsLen
    have hlenVT : vars.length = targs.length := hvarsLenNv.trans htLen.symm
    have hlenBV : bvars.length = vars.length := hbLen.trans hvarsLenNv.symm
    have hbvarsSpec (k : Nat) (hk : k < vars.length) :
        let tk := (targs[k]'(hlenVT ▸ hk)).toNat
        (bvars[k]'(hlenBV.symm ▸ hk)) = (vars[k].1, tk) ∧
        tk < d.nNodes ∧ d.nodeSortExt tk = vars[k].2 ∧
        (∀ sym, d.symRec? vars[k].1 = some sym → vars[k].2 = d.sortOfExt sym.retSort.toNat) := by
      have hkN : k < qnr.a1.toNat - 1 := hvarsLenNv ▸ hk
      rcases hbVarAt k hkN with ⟨vtid, hvP, hvEq⟩
      rcases hbinders k hkN with ⟨vtid', vnr', hvP', hvnr', _, hbEq, htkLt, htkSort, _⟩
      rw [hvP, Option.some.injEq] at hvP'; subst hvP'
      rcases hvarsGet k hk with ⟨vnr, _, hvnr, _, hvkEq, hsymSort⟩
      rw [hvEq] at hvnr hvkEq hsymSort
      cases Option.some.inj (hvnr'.symm.trans hvnr)
      have hbGet : bvars[k]'(hlenBV.symm ▸ hk) =
          (vnr'.a0.toNat, (targs[k]'(hlenVT ▸ hk)).toNat) := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenBV.symm ▸ hk),
          List.getElem?_eq_getElem (hlenVT ▸ hk)] using hbEq
      have htkEq : targs.getD k 0 = targs[k]'(hlenVT ▸ hk) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlenVT ▸ hk)]
      rw [htkEq] at htkLt htkSort; rw [hbGet, hvkEq]; exact ⟨rfl, htkLt, htkSort, hsymSort⟩
    have hfstEq : bvars.map Prod.fst = vars.map Prod.fst :=
      List.ext_getElem (by simp [hlenBV]) fun k _ hk2 => by
        simp only [List.getElem_map]
        exact congrArg Prod.fst (hbvarsSpec k (by simpa using hk2)).1
    rcases buildQuantSubstArgs hvt hsb M VarEnv.empty vars targs hlenVT
      (fun k hk => ⟨(hbvarsSpec k hk).2.1, (hbvarsSpec k hk).2.2.1⟩) with ⟨args, hargsEv⟩
    have hevSubst := dagSubstRel_eval_eq hvt hsb M VarEnv.empty hlenBV (hfstEq ▸ hndB)
      (fun k hk => by
        rcases hbvarsSpec k hk with ⟨hbk, _, _, hsymS⟩
        refine ⟨congrArg Prod.fst hbk, hsymS, ?_⟩; rw [hbk]; exact hargsEv k hk) hsubstRel
    have hbodyBool : ∀ env', ∃ P : Prop, d.evalNodeExt? M bBody.1 env' = some ⟨.bool, P⟩ := by
      rw [hbcs] at hqNonNone; dsimp only at hqNonNone
      simp only [hisQ, ↓reduceIte, hsplit, hresVars] at hqNonNone
      by_cases hallB : ∀ env', ∃ P : Prop, d.evalNodeExt? M bBody.1 env' = some ⟨.bool, P⟩
      · exact hallB
      · simp [hallB] at hqNonNone
    have hiteTrue : (@ite Bool (∀ env', ∃ P : Prop, d.evalNodeExt? M bBody.1 env' = some ⟨.bool, P⟩)
        (Classical.propDecidable _) true false) = true := ite_eq_left hbodyBool
    refine ⟨bodyTid, vars, args, Nat.lt_trans (hbBodyEq ▸ bBody.2) hqLt, ?_,
      by unfold DagView.holdsNodeExt; rw [hevSubst]⟩
    unfold DagView.holdsNodeExt
    conv => lhs; rw [evalNodeExt?_eq d M qTid VarEnv.empty]; unfold evalDagStepExt?
    simp only [hqr, hopQ, hqar, hnotUpd, Bool.false_eq_true, ↓reduceIte, hbcs, hisQ,
      hsplit, hresVars, hiteTrue, hbBodyEq, Bind.bind, Option.bind]
    exact Iff.rfl

private theorem rawDtQuantStepOk_eval
    (hvt : validateDagTablesMode? .fullDtQuant d = some (allSorts, allSyms, allNodes))
    (hsb : d.StrictBinders) (M : Model d.sigExt)
    (hdtAx : DtModelAxioms d.sigExt (Wire.probToDtDecls d.prob) M)
    {step : StepRec} {premTerms : List TermId}
    (hR : RawDtQuantStepOk d.prob d.cert step premTerms)
    (hprems : ∀ t ∈ premTerms, d.holdsTermExt M t) :
    d.holdsTermExt M step.header.concl := by
  have hctx := pureDagEvalCtx_fullDtQuant hvt hsb M VarEnv.empty
  rcases hR with ⟨_, hsplit⟩ | ⟨_, hcore⟩ | ⟨_, hcycle⟩ |
    ⟨_, ⟨qTid, qnr, targs, hpt, hqr, _, hopFa, _, _, hqsub⟩ |
        ⟨_, l0, l1, qTid, qnr, targs, hbin, hu0, _, hqr, _, hopFa, _, _, hqsub⟩⟩ |
    ⟨_, _, l0, qTid, instTid, qnr, targs, hbin, hu0, _, hqr, _, hopEx, _, _, hqsub⟩
  · exact dagDtSplitOk_sound hvt hsb M hdtAx hsplit
  · exact dagDtCoreOk_sound hvt hsb M hdtAx hcore
  · exact dagDtCycleOk_sound hvt hsb M hdtAx hcycle
  · rcases dagQuantSubstOk_eval hvt hsb M (Or.inl rfl) hqsub
      (fun q' hq' => Option.some.inj (hqr.symm.trans hq') ▸ hopFa) with
      ⟨_, vars, args, _, hqIff, hsubIff⟩
    have hqH : d.holdsNodeExt M qTid.toNat VarEnv.empty := hprems qTid (hpt ▸ List.mem_cons_self)
    rw [hqIff] at hqH
    simp only [show (NodeOp.forallOp == .forallOp) = true from rfl, ↓reduceIte] at hqH
    exact hsubIff.mp (evalForallVars_inst vars _ VarEnv.empty args hqH)
  · rcases dagQuantSubstOk_eval hvt hsb M (Or.inl rfl) hqsub
      (fun q' hq' => Option.some.inj (hqr.symm.trans hq') ▸ hopFa) with
      ⟨_, vars, args, _, hqIff, hsubIff⟩
    have hor := (pureDag_binChildren_bool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbin).2.2.2.2.2.2
    have hnot := (pureDag_unwrapNot_holds hctx hu0).2.2.2.2
    cases Classical.em (d.holdsNodeExt M qTid.toNat VarEnv.empty) with
    | inr hnq => exact hor.mpr (Or.inl (hnot.mpr hnq))
    | inl hqH =>
      rw [hqIff] at hqH
      simp only [show (NodeOp.forallOp == .forallOp) = true from rfl, ↓reduceIte] at hqH
      exact hor.mpr (Or.inr (hsubIff.mp (evalForallVars_inst vars _ VarEnv.empty args hqH)))
  · rcases dagQuantSubstOk_eval hvt hsb M (Or.inr rfl) hqsub
      (fun q' hq' => Option.some.inj (hqr.symm.trans hq') ▸ hopEx) with
      ⟨_, vars, args, _, hqIff, hsubIff⟩
    have hor := (pureDag_binChildren_bool hctx (Or.inr (Or.inl ⟨rfl, rfl⟩)) hbin).2.2.2.2.2.2
    have hnot := (pureDag_unwrapNot_holds hctx hu0).2.2.2.2
    cases Classical.em (d.holdsNodeExt M instTid.toNat VarEnv.empty) with
    | inr hnInst => exact hor.mpr (Or.inl (hnot.mpr hnInst))
    | inl hInst =>
      apply hor.mpr; apply Or.inr; rw [hqIff]
      simp only [show (NodeOp.existsOp == .forallOp) = false from rfl, Bool.false_eq_true,
        ↓reduceIte]
      exact evalExistsVars_intro vars _ VarEnv.empty args (hsubIff.mpr hInst)

end FullQuantRules

/-- **Extended `.fullDtQuant` Soundness of `RawDtQuantStepOk` (`0x00C0..0x00C2`, `0x00D0..0x00D8`)
under `DtModelAxioms` (`<= std3`).** -/
public theorem rawDtQuantStepOk_soundDt : StepRuleSoundDt RawDtQuantStepOk := by
  intro p c allSorts allSyms allNodes step premTerms
  dsimp only
  intro _ _ hvt hsb hdtWf _ _ hR M₀ hdtAx hprems
  have hdtLift := (evalNodeExt?_typed hvt hsb hdtWf hdtAx).2.2
  exact rawDtQuantStepOk_eval hvt hsb ((DagView.mk p c).liftModelExt M₀) hdtLift hR
    fun t ht => (hprems t ht).2

#assert_std3 rawDtQuantStepOk_soundDt

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs
