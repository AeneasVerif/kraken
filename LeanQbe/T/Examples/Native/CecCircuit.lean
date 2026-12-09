/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.Native.CecProc
public import LeanQbe.T.Examples.Cec.Netlist.AigLower
public import LeanQbe.T.Examples.Bitblast.Ref.Aig

/-! In-Lean combinational circuit bridge (`0` ISA imports, `<= std3`) over `CecProc`. -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.Native.CecCircuit
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist LeanQbe.T.Examples.Native.CecProc

/-! ## Shared Helpers -/
private abbrev LitOk (g : Aig) (l : UInt32) : Prop := (l >>> 1).toNat < g.A + 1 + g.nodes.size
private theorem lsr1_xor_one_lt_cc {g : Aig} {l : UInt32} (hl : LitOk g l) : LitOk g (l ^^^ 1) := by
  have h : (l ^^^ 1) >>> 1 = l >>> 1 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i
    simp [BitVec.getLsbD_ushiftRight]
  simpa [LitOk, h] using hl
private theorem ext_lt {g g' : Aig} {l : UInt32} (hExt : g ≤ g') (hl : LitOk g l) : LitOk g' l :=
  Nat.lt_of_lt_of_le hl (by have := hExt.1; have := hExt.2.1; omega)
private theorem lsr1_ofNat2_cc {k : Nat} (hb : 2 * k < 4294967296) :
    (UInt32.ofNat (2 * k) >>> 1).toNat = k := by
  rw [UInt32.toNat_shiftRight, show (UInt32.ofNat (2 * k)).toNat = 2 * k by
      simp [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb], show (1 : UInt32).toNat = 1 from rfl,
    show 1 % 32 = 1 from rfl, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
private theorem emitAnd_spec_cc {g g' : Aig} {lhs rhs out : UInt32} (hl : LitOk g lhs)
    (hr : LitOk g rhs) (h : emitAnd g lhs rhs = .ok (g', out)) :
    (g ≤ g' ∧ g'.nodes.size ≤ g.nodes.size + 1 ∧ LitOk g' out) ∧
      (g.Wf → g'.Wf ∧ ∀ ρ, g'.evalLit ρ out = (g.evalLit ρ lhs && g.evalLit ρ rhs)) := by
  unfold emitAnd at h; split at h
  · next hc => simp at h; rcases h with ⟨rfl, rfl⟩; exact ⟨⟨Aig.extends_rfl g, by omega,
      by simp [LitOk]; omega⟩, fun hw => ⟨hw, fun ρ => by
        rcases (Bool.or_eq_true _ _).mp hc with h0 | h0 <;>
          (have := beq_iff_eq.mp h0; subst this; simp)⟩⟩
  repeat (split at h; · (next h1 =>
    simp at h; rcases h with ⟨rfl, rfl⟩; have := beq_iff_eq.mp h1; subst this
    exact ⟨⟨Aig.extends_rfl g, by omega, by assumption⟩, fun hw => ⟨hw, fun _ => by simp⟩⟩))
  split at h
  · next hi => simp at h; rcases h with ⟨rfl, rfl⟩; have := beq_iff_eq.mp hi; subst this; exact
      ⟨⟨Aig.extends_rfl g, by omega, by simp [LitOk]; omega⟩, fun hw => ⟨hw, fun ρ => by
        rw [Aig.evalLit_zero, Aig.evalLit_xor_one]; cases g.evalLit ρ rhs <;> rfl⟩⟩
  split at h
  · next hbd => simp only [Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact
      ⟨⟨Aig.pushNode_extends g lhs rhs, by simp, by
          rw [LitOk]; dsimp only [Aig.pushNode]; rw [lsr1_ofNat2_cc hbd]; simp⟩,
        fun hw => ⟨Aig.pushNode_wf hw hl hr, fun ρ => Aig.pushNode_evalLit hw ρ hl hr hbd⟩⟩
  · simp at h
private structure CombMiterWf (g0 g1 : Aig) (outs0 outs1 : List UInt32) : Prop where
  hw : g0.Wf ∧ g1.Wf
  hA : g0.A = g1.A
  hbd : g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes
  houts : 1 ≤ outs0.length ∧ outs0.length ≤ cecMaxOut ∧ outs0.length = outs1.length
  hlits : (∀ l ∈ outs0, LitOk g0 l) ∧ (∀ l ∈ outs1, LitOk g1 l)
private theorem CombMiterWf.equiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (w : CombMiterWf g0 g1 outs0 outs1) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs]
      ⟨cecAccept64, resOuts⟩) : ∀ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] = g1.evalLit ρ (outs1[i]'(w.houts.2.2 ▸ hi)) :=
  combMiter_equiv w.hw.1 w.hw.2 w.hA w.hbd w.houts.2.2 w.hlits.1 w.hlits.2
    (miterEquiv_of_cecPost_encode (combMiterProb_wf w.hw.1 w.hw.2 w.hA w.hbd w.houts.1 w.houts.2.1
      w.houts.2.2 w.hlits.1 w.hlits.2) hpost)
private theorem CombMiterWf.nonequiv {g0 g1 : Aig} {outs0 outs1 : List UInt32}
    (w : CombMiterWf g0 g1 outs0 outs1) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[encodeCecProbOf (combMiterProb g0 outs0 g1 outs1), hintsBs]
      ⟨cecSat64, resOuts⟩) : ∃ (ρ : Nat → Bool) (i : Nat) (hi : i < outs0.length),
      g0.evalLit ρ outs0[i] ≠ g1.evalLit ρ (outs1[i]'(w.houts.2.2 ▸ hi)) :=
  combMiter_nonequiv w.hw.1 w.hw.2 w.hA w.hbd w.houts.2.2 w.hlits.1 w.hlits.2
    (miterNonEquiv_of_cecPost_encode (combMiterProb_wf w.hw.1 w.hw.2 w.hA w.hbd w.houts.1
      w.houts.2.1 w.houts.2.2 w.hlits.1 w.hlits.2) hpost)
private theorem cec_interpReal_of_bytes {workCap fuel : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm) {g0 g1 : Aig}
    {outs0 outs1 : List UInt32} {bs hintsBs : List UInt8} {ret : UInt64}
    (hbytes : bs = encodeCecProbOf (combMiterProb g0 outs0 g1 outs1))
    (hdom : cecDom workCap #[bs, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap)
      (inputsToByteArrays #[bs, hintsBs]) fuel).toCallResult = .ok ⟨ret, #[]⟩) :
    (cecProc workCap).Returns #[bs, hintsBs] ⟨ret, #[]⟩ := by
  rw [hbytes] at hdom hrun ⊢; exact cec_interpReal_returns r hdec hdom hrun

/-! ## Part A: `ElabNetlist` Combinational Bridge -/
@[expose] public def elabCombMiterProb (nl0 nl1 : ElabNetlist) : CecProb :=
  match lowerElabToAig nl0, lowerElabToAig nl1 with
  | .ok (g0, _, outs0), .ok (g1, _, outs1) => combMiterProb g0 outs0.toList g1 outs1.toList
  | _, _ => { orig := { A := 0, nodes := #[] }, outs := [] }
@[expose] public def elabCombMiterBytes (nl0 nl1 : ElabNetlist) :=
  encodeCecProbOf (elabCombMiterProb nl0 nl1)
@[expose] public def checkElabCombPairWf (nl0 nl1 : ElabNetlist) : Bool :=
  checkElabWf nl0 && checkElabWf nl1 && (nl0.flops.size == 0) && (nl1.flops.size == 0) &&
  (nl0.piIds.size == nl1.piIds.size) && (nl0.poSigs.size == nl1.poSigs.size) &&
  decide (1 ≤ nl0.poSigs.size) && decide (nl0.poSigs.size ≤ cecMaxOut) &&
  match lowerElabToAig nl0, lowerElabToAig nl1 with
  | .ok (g0, _, _), .ok (g1, _, _) =>
    decide (g0.A + 1 + g0.nodes.size + g1.nodes.size < cecMaxNodes)
  | _, _ => false
@[expose] public def evalCombOut (nl : ElabNetlist) (inp : Bits nl.piIds.size) :
    Bits nl.poSigs.size := evalNetlistOut nl inp (fun _ => false)
private theorem aig_evalLit_congr {g : Aig} {ρ1 ρ2 : Nat → Bool}
    (h : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) (l : UInt32) : g.evalLit ρ1 l = g.evalLit ρ2 l := by
  have hi : Aig.initVals g.A ρ1 = Aig.initVals g.A ρ2 := by
    unfold Aig.initVals; congr 1; funext i; have hlt := i.isLt
    by_cases h0 : i.val = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne h0]; exact h i.val (Nat.pos_of_ne_zero h0) (Nat.le_of_lt_succ hlt)
  simp only [Aig.evalLit, Aig.evalNode, Aig.evalNodes, hi]
private abbrev LmOk (g : Aig) (lm : Array UInt32) (n : Nat) :=
  lm.size = n ∧ ∀ id < n, LitOk g (lm.getD id 0)
private theorem lmOk_ext {g g' : Aig} {lm : Array UInt32} {n : Nat} (h : g ≤ g')
    (hm : LmOk g lm n) : LmOk g' lm n := ⟨hm.1, fun id hid => ext_lt h (hm.2 id hid)⟩
private theorem lmOk_set {g : Aig} {lm : Array UInt32} {n outId : Nat} {outLit : UInt32}
    (hm : LmOk g lm n) (hout : outId < lm.size) (hl : LitOk g outLit) :
    LmOk g (lm.set outId outLit hout) n := by
  refine ⟨by rw [Array.size_set, hm.1], fun id hid => ?_⟩
  have hid' : id < lm.size := hm.1.symm ▸ hid
  simp only [Array.getD_eq_getD_getElem?]
  by_cases he : outId = id
  · subst he; rw [Array.getElem?_set_self, Option.getD_some]; exact hl
  · have h := hm.2 id hid
    rw [Array.getElem?_set_ne (ne := he), ← Array.getD_eq_getD_getElem?]
    exact h
private theorem litOk_zero (g : Aig) : LitOk g 0 := by
  change ((0 : UInt32) >>> 1).toNat < g.A + 1 + g.nodes.size
  rw [show ((0 : UInt32) >>> 1).toNat = 0 from rfl]; omega
private theorem litOk_one (g : Aig) : LitOk g 1 := by
  change ((1 : UInt32) >>> 1).toNat < g.A + 1 + g.nodes.size
  rw [show ((1 : UInt32) >>> 1).toNat = 0 from rfl]; omega
private theorem of_not_decide_eq_false {p : Prop} [Decidable p]
    (h : ¬(!decide p) = true) : p := by
  cases hp : decide p <;> rw [hp] at h <;> first | exact of_decide_eq_true hp | exact absurd rfl h
private theorem not_decide_eq_false_of {p : Prop} [Decidable p] (hp : p) :
    (!decide p) = false := by
  rw [decide_eq_true hp]; rfl
private theorem sizedInputs_pair (a b : SizedBytes) :
    sizedInputs #[a, b] = #[a.toList, b.toList] := by
  apply Array.ext'
  simp only [sizedInputs, Array.toList_map, List.map_cons, List.map_nil]
private theorem ex_bind {α β} {m : Except String α} {f : α → Except String β} {r : β}
    (h : (m >>= f) = .ok r) : ∃ a, m = .ok a ∧ f a = .ok r := by
  cases m with
  | error _ => simp only [bind, Except.bind, reduceCtorEq] at h
  | ok a => exact ⟨a, rfl, h⟩
private theorem emitAnd_lit {g g' : Aig} {a b out : UInt32} (ha : LitOk g a) (hb : LitOk g b)
    (h : emitAnd g a b = .ok (g', out)) : g ≤ g' ∧ LitOk g' out :=
  let hs := (emitAnd_spec_cc ha hb h).1; ⟨hs.1, hs.2.2⟩
private theorem emitOr_lit {g g' : Aig} {a b out : UInt32} (ha : LitOk g a) (hb : LitOk g b)
    (h : emitOr g a b = .ok (g', out)) : g ≤ g' ∧ LitOk g' out := by
  obtain ⟨_, h1, h2⟩ := ex_bind h; simp only [Except.ok.injEq, Prod.mk.injEq] at h2
  rcases h2 with ⟨rfl, rfl⟩
  have s := emitAnd_lit (lsr1_xor_one_lt_cc ha) (lsr1_xor_one_lt_cc hb) h1
  exact ⟨s.1, lsr1_xor_one_lt_cc s.2⟩
private theorem emitXor_lit {g g' : Aig} {a b out : UInt32} (ha : LitOk g a) (hb : LitOk g b)
    (h : emitXor g a b = .ok (g', out)) : g ≤ g' ∧ LitOk g' out := by
  obtain ⟨_, h1, h⟩ := ex_bind h; obtain ⟨_, h2, h⟩ := ex_bind h; have s1 := emitAnd_lit ha hb h1
  have s2 := emitAnd_lit (lsr1_xor_one_lt_cc (ext_lt s1.1 ha))
    (lsr1_xor_one_lt_cc (ext_lt s1.1 hb)) h2
  have s3 := emitAnd_lit (lsr1_xor_one_lt_cc (ext_lt s2.1 s1.2)) (lsr1_xor_one_lt_cc s2.2) h
  exact ⟨Aig.extends_trans s1.1 (Aig.extends_trans s2.1 s3.1), s3.2⟩
private theorem emitIte_lit {g g' : Aig} {c t f out : UInt32} (hc : LitOk g c) (ht : LitOk g t)
    (hf : LitOk g f) (h : emitIte g c t f = .ok (g', out)) : g ≤ g' ∧ LitOk g' out := by
  obtain ⟨_, h1, h⟩ := ex_bind h; obtain ⟨_, h2, h⟩ := ex_bind h; have s1 := emitAnd_lit hc ht h1
  have s2 := emitAnd_lit (lsr1_xor_one_lt_cc (ext_lt s1.1 hc)) (ext_lt s1.1 hf) h2
  have s3 := emitOr_lit (ext_lt s2.1 s1.2) s2.2 h
  exact ⟨Aig.extends_trans s1.1 (Aig.extends_trans s2.1 s3.1), s3.2⟩
private abbrev ExprLit (e : CombNetExpr) (lm : Array UInt32) (n : Nat) : Prop :=
  ∀ {g0 g1 o}, LmOk g0 lm n → (∀ id ∈ e.deps, id < n) →
    lowerCombExpr g0 lm e = .ok (g1, o) → g0 ≤ g1 ∧ LitOk g1 o
private theorem lowerBin_lit {g g' : Aig} {lm : Array UInt32} {n : Nat} {a b : CombNetExpr}
    {out : UInt32} (hop : Aig → UInt32 → UInt32 → Except String (Aig × UInt32))
    (hok : ∀ {g0 g1 x y o}, LitOk g0 x → LitOk g0 y → hop g0 x y = .ok (g1, o) →
      g0 ≤ g1 ∧ LitOk g1 o) (hm : LmOk g lm n) (he : ∀ id ∈ a.deps ++ b.deps, id < n)
    (ia : ExprLit a lm n) (ib : ExprLit b lm n) (h : (lowerCombExpr g lm a >>= fun p1 =>
      lowerCombExpr p1.1 lm b >>= fun p2 => hop p2.1 p1.2 p2.2) = .ok (g', out)) :
    g ≤ g' ∧ LitOk g' out := by
  obtain ⟨_, h1, h⟩ := ex_bind h; have ha := ia hm (fun _ d => he _ (List.mem_append_left _ d)) h1
  obtain ⟨_, h2, h⟩ := ex_bind h
  have hb := ib (lmOk_ext ha.1 hm) (fun _ d => he _ (List.mem_append_right _ d)) h2
  have hc := hok (ext_lt hb.1 ha.2) hb.2 h
  exact ⟨Aig.extends_trans ha.1 (Aig.extends_trans hb.1 hc.1), hc.2⟩
private theorem lowerCombExpr_lit {g g' : Aig} {lm : Array UInt32} {n : Nat} {e : CombNetExpr}
    {out : UInt32} (hm : LmOk g lm n) (he : ∀ id ∈ e.deps, id < n)
    (h : lowerCombExpr g lm e = .ok (g', out)) : g ≤ g' ∧ LitOk g' out := by
  induction e generalizing g g' out with
  | const v =>
    cases v <;> unfold lowerCombExpr at h <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩
    · exact ⟨Aig.extends_rfl g, litOk_zero g⟩
    · exact ⟨Aig.extends_rfl g, litOk_one g⟩
  | net _ =>
    unfold lowerCombExpr at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm.2 _ (he _ (List.mem_of_getElem? (i := 0) rfl))⟩
  | not _ ih =>
    unfold lowerCombExpr at h; obtain ⟨_, h1, h2⟩ := ex_bind h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, rfl⟩
    have hs := ih hm (fun _ d => he _ d) h1
    exact ⟨hs.1, lsr1_xor_one_lt_cc hs.2⟩
  | and _ _ ia ib => exact lowerBin_lit emitAnd emitAnd_lit hm he ia ib h
  | or _ _ ia ib => exact lowerBin_lit emitOr emitOr_lit hm he ia ib h
  | xor _ _ ia ib => exact lowerBin_lit emitXor emitXor_lit hm he ia ib h
  | ite _ _ _ ic it iff =>
    unfold lowerCombExpr at h
    obtain ⟨_, h1, h⟩ := ex_bind h; obtain ⟨_, h2, h⟩ := ex_bind h; obtain ⟨_, h3, h4⟩ := ex_bind h
    have sc := ic hm (fun _ d => he _ (List.mem_append_left _ (List.mem_append_left _ d))) h1
    have st := it (lmOk_ext sc.1 hm)
      (fun _ d => he _ (List.mem_append_left _ (List.mem_append_right _ d))) h2
    have sf := iff (lmOk_ext st.1 (lmOk_ext sc.1 hm))
      (fun _ d => he _ (List.mem_append_right _ d)) h3
    have si := emitIte_lit (ext_lt (Aig.extends_trans st.1 sf.1) sc.2) (ext_lt sf.1 st.2) sf.2 h4
    exact ⟨Aig.extends_trans sc.1 (Aig.extends_trans st.1 (Aig.extends_trans sf.1 si.1)), si.2⟩
private theorem lowerDrivers_lit {g g' : Aig} {lm lm' : Array UInt32} {n : Nat}
    {ds : List CombNetDriver} (hm : LmOk g lm n)
    (hb : ∀ d ∈ ds, d.outId < n ∧ ∀ id ∈ d.expr.deps, id < n)
    (h : lowerDrivers g lm ds = .ok (g', lm')) : g ≤ g' ∧ LmOk g' lm' n := by
  induction ds generalizing g lm with
  | nil =>
    simp only [lowerDrivers, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, hm⟩
  | cons d _ ih =>
    unfold lowerDrivers at h; obtain ⟨_, h1, h⟩ := ex_bind h
    have hd := hb d List.mem_cons_self; have hc := lowerCombExpr_lit hm hd.2 h1
    have hout : d.outId < lm.size := hm.1.symm ▸ hd.1; simp only [hout, ↓reduceDIte] at h
    have h2 := ih (lmOk_set (lmOk_ext hc.1 hm) hout hc.2) (fun d' hd' => hb d' (.tail d hd')) h
    exact ⟨Aig.extends_trans hc.1 h2.1, h2.2⟩
private theorem initLitMap_lit (nl : ElabNetlist)
    (hcap : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) :
    LmOk { A := nl.piIds.size + nl.flops.size, nodes := #[] } (initLitMap nl) nl.numNets := by
  refine ⟨by simp only [initLitMap, Array.size_ofFn], fun id hid => ?_⟩
  simp only [Array.getD_eq_getD_getElem?, initLitMap, Array.getElem?_ofFn, hid, ↓reduceDIte,
    Option.getD_some, LitOk, Array.size_empty, Nat.add_zero]
  split
  · next i _ => rw [lsr1_ofNat2_cc (by have := i.isLt; omega)]; omega
  · split
    · next j _ => rw [lsr1_ofNat2_cc (by have := j.isLt; omega)]; omega
    · rw [show ((0 : UInt32) >>> 1).toNat = 0 from rfl]; omega
private theorem lowerElabToAig_comb_lit {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    (hfl0 : nl.flops.size = 0) {g n o} (hl : lowerElabToAig nl = .ok (g, n, o)) :
    g.A = nl.piIds.size ∧ o.size = nl.poSigs.size ∧ ∀ l ∈ o.toList, LitOk g l := by
  unfold lowerElabToAig at hl; split at hl
  · simp only [bind, Except.bind, reduceCtorEq] at hl
  · next hnot =>
    have hP := checkElabWf_parts hwf; simp only [bind, Except.bind] at hl
    obtain ⟨_, hdrv, hl⟩ := ex_bind hl
    have hnot' : 2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296 :=
      of_not_decide_eq_false hnot
    have hdl := lowerDrivers_lit (initLitMap_lit nl hnot') hP.2.2.2.1 hdrv
    simp only [Array.size_eq_zero_iff.mp hfl0, lowerFlopsAux, Except.ok.injEq, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, _, rfl⟩
    refine ⟨by rw [← hdl.1.1, hfl0, Nat.add_zero], Array.size_map, fun l hm => ?_⟩
    simp only [Array.toList_map, List.mem_map] at hm; rcases hm with ⟨s, hs, rfl⟩
    cases s with
    | const v => cases v <;> first | exact litOk_zero _ | exact litOk_one _
    | net id => exact hdl.2.2 id (hP.2.1 _ hs id (List.mem_of_getElem? (i := 0) rfl))
private theorem elim_checkElabCombPairWf {nl0 nl1 : ElabNetlist}
    (h : checkElabCombPairWf nl0 nl1 = true) :
    checkElabWf nl0 = true ∧ checkElabWf nl1 = true ∧ nl0.piIds.size = nl1.piIds.size ∧
      nl0.poSigs.size = nl1.poSigs.size ∧ ∃ g0 n0 o0 g1 n1 o1,
        lowerElabToAig nl0 = .ok (g0, n0, o0) ∧ lowerElabToAig nl1 = .ok (g1, n1, o1) ∧
        g0.A = nl0.piIds.size ∧ g1.A = nl1.piIds.size ∧ o0.size = nl0.poSigs.size ∧
        o1.size = nl1.poSigs.size ∧ CombMiterWf g0 g1 o0.toList o1.toList := by
  unfold checkElabCombPairWf at h; cases h0 : lowerElabToAig nl0 <;> cases h1 : lowerElabToAig nl1
  all_goals try (simp only [h0, h1, Bool.and_false, Bool.false_eq_true] at h; done)
  next p0 p1 =>
    rcases p0 with ⟨g0, n0, o0⟩; rcases p1 with ⟨g1, n1, o1⟩
    simp only [h0, h1, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hwf0, hwf1⟩, hfl0⟩, hfl1⟩, hpi⟩, hpo⟩, hne⟩, hle⟩, hbd⟩
    have hl0 := lowerElabToAig_comb_lit hwf0 hfl0 h0
    have hl1 := lowerElabToAig_comb_lit hwf1 hfl1 h1
    exact ⟨hwf0, hwf1, hpi, hpo, g0, n0, o0, g1, n1, o1, rfl, rfl, hl0.1, hl1.1, hl0.2.1, hl1.2.1,
      ⟨⟨(lowerElabToAig_sound hwf0 h0).1, (lowerElabToAig_sound hwf1 h1).1⟩, by omega, hbd,
        ⟨by simp only [Array.length_toList, hl0.2.1]; exact hne,
         by simp only [Array.length_toList, hl0.2.1]; exact hle,
         by simp only [Array.length_toList, hl0.2.1, hl1.2.1, hpo]⟩, ⟨hl0.2.2, hl1.2.2⟩⟩⟩
private theorem elabCombMiter_bytes_eq {nl0 nl1 : ElabNetlist} {g0 n0 o0 g1 n1 o1}
    (h0 : lowerElabToAig nl0 = .ok (g0, n0, o0)) (h1 : lowerElabToAig nl1 = .ok (g1, n1, o1)) :
    elabCombMiterBytes nl0 nl1 = encodeCecProbOf (combMiterProb g0 o0.toList g1 o1.toList) := by
  simp only [elabCombMiterBytes, elabCombMiterProb, h0, h1]
private theorem evalNetlistOut_eq_aig {nl : ElabNetlist} (hwf : checkElabWf nl = true)
    {g n o} (hl : lowerElabToAig nl = .ok (g, n, o)) (hA : g.A = nl.piIds.size)
    (ho : o.size = nl.poSigs.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    {ρ : Nat → Bool} (hρ : ∀ (k : Nat) (hk : k < nl.piIds.size), inp ⟨k, hk⟩ = ρ (k + 1))
    (j : Fin nl.poSigs.size) :
    evalNetlistOut nl inp st j =
      g.evalLit ρ (o.toList[j.val]'(by rw [Array.length_toList, ho]; exact j.isLt)) := by
  have hAg : ∀ k, 1 ≤ k → k ≤ g.A → encodeEnv nl inp st k = ρ k := fun k hk1 hk2 => by
    rw [hA] at hk2; have hlt : k - 1 < nl.piIds.size := by omega
    simp only [encodeEnv, beq_false_of_ne (by omega : k ≠ 0), Bool.false_eq_true, ↓reduceIte,
      hlt, ↓reduceDIte, hρ _ hlt, Nat.sub_add_cancel hk1]
  rw [← (lowerElabToAig_sound hwf hl).2.2 inp st j, aig_evalLit_congr hAg,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [ho]; exact j.isLt),
    Option.getD_some, Array.getElem_toList]
public theorem cecDom_elabCombMiter_of_wf {w : Nat} {nl0 nl1 : ElabNetlist} {hintsBs : List UInt8}
    (hcheck : checkElabCombPairWf nl0 nl1 = true)
    (hle : 20 + 8 * cecMaxNodes + 8 * cecMaxOut + hintsBs.length + w ≤ maxNativeArenaBytes) :
    cecDom w #[elabCombMiterBytes nl0 nl1, hintsBs] = true := by
  obtain ⟨_, _, _, _, g0, _, o0, g1, _, o1, h0, h1, _, _, _, _, hw⟩ :=
    elim_checkElabCombPairWf hcheck
  have := hw.hbd; have := hw.houts.2.1; rw [elabCombMiter_bytes_eq h0 h1]
  exact cecDom_combMiter_of_le (by omega)
public abbrev ElabCombEquiv (nl0 nl1 : ElabNetlist) : Prop :=
  ∃ (hpi : nl0.piIds.size = nl1.piIds.size) (hpo : nl0.poSigs.size = nl1.poSigs.size),
    ∀ (inp : Bits nl0.piIds.size) (st0 : Bits nl0.flops.size) (st1 : Bits nl1.flops.size),
      Bits.cast hpo (evalNetlistOut nl0 inp st0) = evalNetlistOut nl1 (Bits.cast hpi inp) st1
public abbrev ElabCombNonEquiv (nl0 nl1 : ElabNetlist) : Prop :=
  ∃ (hpi : nl0.piIds.size = nl1.piIds.size) (hpo : nl0.poSigs.size = nl1.poSigs.size)
    (inp : Bits nl0.piIds.size) (j : Fin nl0.poSigs.size), ∀ st0 st1,
      evalNetlistOut nl0 inp st0 j ≠ evalNetlistOut nl1 (Bits.cast hpi inp) st1 (j.cast hpo)
public theorem cecProveElabEquivOfPost {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[elabCombMiterBytes nl0 nl1, hintsBs] ⟨cecAccept64, resOuts⟩) :
    ElabCombEquiv nl0 nl1 := by
  obtain ⟨hw0, hw1, hpi, hpo, _, _, _, _, _, _, h0, h1, hA0, hA1, ho0, ho1, hw⟩ :=
    elim_checkElabCombPairWf hcheck
  rw [elabCombMiter_bytes_eq h0 h1] at hpost; have heq := hw.equiv hpost
  refine ⟨hpi, hpo, fun inp st0 st1 => funext fun j => ?_⟩; let ρ : Nat → Bool := fun n =>
    if h : 1 ≤ n ∧ n - 1 < nl0.piIds.size then inp ⟨n - 1, h.2⟩ else false
  have hL := evalNetlistOut_eq_aig hw0 h0 hA0 ho0 inp st0 (ρ := ρ)
    (fun k hk => by simp only [ρ, Nat.le_add_left, Nat.add_sub_cancel, hk, and_self, ↓reduceDIte])
    (j.cast hpo.symm)
  have hR := evalNetlistOut_eq_aig hw1 h1 hA1 ho1 (Bits.cast hpi inp) st1 (ρ := ρ)
    (fun k hk => by
      rw [Bits.cast_apply]; simp only [Fin.cast, ρ, Nat.le_add_left, Nat.add_sub_cancel,
        hpi ▸ hk, and_self, ↓reduceDIte]) j
  simp only [Bits.cast_apply, Fin.cast] at hL ⊢; rw [hL, hR]
  exact heq ρ j.val (by rw [Array.length_toList, ho0]; exact Nat.lt_of_lt_of_eq j.isLt hpo.symm)
public theorem cecProveElabEquiv {workCap : Nat} {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[elabCombMiterBytes nl0 nl1, hintsBs]
      ⟨cecAccept64, resOuts⟩) :
    ElabCombEquiv nl0 nl1 := cecProveElabEquivOfPost hcheck (NativeProc.post_of_returns hret)
public theorem cecProveElabEquivOfSized {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (hsb0 : sb0.toList = elabCombMiterBytes nl0 nl1)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, resOuts⟩) : ElabCombEquiv nl0 nl1 :=
  cecProveElabEquivOfPost hcheck
    (by rw [sizedInputs_pair, hsb0] at hpost; exact hpost)
private theorem elabCombMiter_bytes_eq_of_wf {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) :
    ∃ g0 o0 g1 o1, elabCombMiterBytes nl0 nl1 = encodeCecProbOf (combMiterProb g0 o0 g1 o1) :=
  let ⟨_, _, _, _, g0, _, o0, g1, _, o1, h0, h1, _⟩ := elim_checkElabCombPairWf hcheck
  ⟨g0, o0.toList, g1, o1.toList, elabCombMiter_bytes_eq h0 h1⟩
public theorem cecProveElabEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm) {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) {hintsBs : List UInt8}
    (hdom : cecDom workCap #[elabCombMiterBytes nl0 nl1, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) (inputsToByteArrays
      #[elabCombMiterBytes nl0 nl1, hintsBs]) fuel).toCallResult = .ok ⟨cecAccept64, #[]⟩) :
    ElabCombEquiv nl0 nl1 :=
  let ⟨_, _, _, _, hb⟩ := elabCombMiter_bytes_eq_of_wf hcheck
  cecProveElabEquiv hcheck (cec_interpReal_of_bytes r hdec hb hdom hrun)
public theorem cecProveElabNonEquiv {workCap : Nat} {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[elabCombMiterBytes nl0 nl1, hintsBs] ⟨cecSat64, resOuts⟩) :
    ElabCombNonEquiv nl0 nl1 := by
  obtain ⟨hw0, hw1, hpi, hpo, _, _, _, _, _, _, h0, h1, hA0, hA1, ho0, ho1, hw⟩ :=
    elim_checkElabCombPairWf hcheck; rw [elabCombMiter_bytes_eq h0 h1] at hret
  obtain ⟨ρ, i, hi, hneO⟩ := hw.nonequiv (NativeProc.post_of_returns hret)
  have hi0 : i < nl0.poSigs.size := by simp only [Array.length_toList, ho0] at hi; exact hi
  let inp : Bits nl0.piIds.size := fun p => ρ (p.val + 1)
  refine ⟨hpi, hpo, inp, ⟨i, hi0⟩, fun st0 st1 => ?_⟩
  have hL := evalNetlistOut_eq_aig hw0 h0 hA0 ho0 inp st0 (fun _ _ => rfl) ⟨i, hi0⟩
  have hR := evalNetlistOut_eq_aig hw1 h1 hA1 ho1 (Bits.cast hpi inp) st1
    (fun _ _ => by rw [Bits.cast_apply]; rfl) (Fin.cast hpo ⟨i, hi0⟩); rw [hL, hR]; exact hneO
public theorem cecProveElabNonEquivOfInterpBA {workCap fuel : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm) {nl0 nl1 : ElabNetlist}
    (hcheck : checkElabCombPairWf nl0 nl1 = true) {hintsBs : List UInt8}
    (hdom : cecDom workCap #[elabCombMiterBytes nl0 nl1, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) (inputsToByteArrays
      #[elabCombMiterBytes nl0 nl1, hintsBs]) fuel).toCallResult = .ok ⟨cecSat64, #[]⟩) :
    ElabCombNonEquiv nl0 nl1 :=
  let ⟨_, _, _, _, hb⟩ := elabCombMiter_bytes_eq_of_wf hcheck
  cecProveElabNonEquiv hcheck (cec_interpReal_of_bytes r hdec hb hdom hrun)

/-! ## Part B: Combinational Gate DAG & Pure-Lean Bitvector Circuit DSL -/
public inductive BoolExpr where
  | const (val : Bool) | input (idx : Nat) | not (e : BoolExpr)
  | and (a b : BoolExpr) | or (a b : BoolExpr) | xor (a b : BoolExpr) | ite (c t f : BoolExpr)
  deriving DecidableEq, Repr, Inhabited
@[expose] public def BoolExpr.eval (ρ : Nat → Bool) : BoolExpr → Bool
  | .const v => v | .input i => ρ i | .not e => !(e.eval ρ)
  | .and a b => a.eval ρ && b.eval ρ | .or a b => a.eval ρ || b.eval ρ
  | .xor a b => a.eval ρ ^^ b.eval ρ | .ite c t f => if c.eval ρ then t.eval ρ else f.eval ρ
public inductive CombNode where
  | const (val : Bool) | input (idx : Nat) | not (a : Nat) | and (a b : Nat)
  deriving DecidableEq, Repr, Inhabited
@[expose] public def CombNode.evalAt (vals : Array Bool) (ρ : Nat → Bool) : CombNode → Bool
  | .const v => v | .input idx => ρ idx
  | .not a => !(vals.getD a false) | .and a b => vals.getD a false && vals.getD b false
@[expose] public def CombNode.checkWf (numInputs lim : Nat) : CombNode → Bool
  | .const _ => true | .input idx => decide (idx < numInputs)
  | .not a => decide (a < lim) | .and a b => decide (a < lim) && decide (b < lim)
public structure CombCircuit where
  numInputs : Nat
  nodes : List CombNode
  outs : List Nat
  deriving DecidableEq, Repr, Inhabited
@[expose] public def CombCircuit.evalNodes (c : CombCircuit) (ρ : Nat → Bool) :=
  c.nodes.foldl (fun acc nd => acc.push (nd.evalAt acc ρ)) #[]
@[expose] public def CombCircuit.evalOut (c : CombCircuit) (ρ : Nat → Bool) (i : Nat) :=
  (c.evalNodes ρ).getD (c.outs.getD i 0) false
@[expose] public def CombCircuit.eval (c : CombCircuit) (ρ : Nat → Bool) := c.evalOut ρ 0
@[expose] public def checkCombNodesWf (nIn idx : Nat) : List CombNode → Bool
  | [] => true | nd :: r => nd.checkWf nIn idx && checkCombNodesWf nIn (idx + 1) r
@[expose] public def CombCircuit.checkWf (c : CombCircuit) : Bool :=
  checkCombNodesWf c.numInputs 0 c.nodes && c.outs.all (fun o => decide (o < c.nodes.length))
public structure CombState where
  numInputs : Nat := 0
  size : Nat := 0
  nodesRev : List CombNode := []
  deriving Repr, Inhabited
namespace CombState
@[expose] public def emit (st : CombState) (nd : CombNode) :=
  (st.size, { st with size := st.size + 1, nodesRev := nd :: st.nodesRev })
@[expose] public def const (st : CombState) (v : Bool) := st.emit (.const v)
@[expose] public def input (st : CombState) (idx : Nat) : Nat × CombState :=
  ({ st with numInputs := max st.numInputs (idx + 1) }).emit (.input idx)
@[expose] public def not (st : CombState) (a : Nat) := st.emit (.not a)
@[expose] public def and (st : CombState) (a b : Nat) := st.emit (.and a b)
@[expose] public def or (st : CombState) (a b : Nat) : Nat × CombState :=
  let (na, st) := st.not a; let (nb, st) := st.not b; let (ab, st) := st.and na nb; st.not ab
@[expose] public def xor (st : CombState) (a b : Nat) : Nat × CombState :=
  let (o, st) := st.or a b; let (ab, st) := st.and a b; let (nab, st) := st.not ab; st.and o nab
@[expose] public def ite (st : CombState) (c t f : Nat) : Nat × CombState :=
  let (nc, st) := st.not c; let (ct, st) := st.and c t; let (ncf, st) := st.and nc f; st.or ct ncf
@[expose] public def shiftNode (s : Nat) : CombNode → CombNode
  | .not a => .not (a + s) | .and a b => .and (a + s) (b + s) | nd => nd
@[expose] public def shiftRev (b : Nat) (acc : List CombNode) : List CombNode → List CombNode
  | [] => acc | nd :: rest => shiftRev b (shiftNode b nd :: acc) rest
@[expose] public def importState (st : CombState) (c : CombCircuit) : CombState :=
  { numInputs := max st.numInputs c.numInputs, size := st.size + c.nodes.length,
    nodesRev := shiftRev st.size st.nodesRev c.nodes }
@[expose] public def importCircuit (st : CombState) (c : CombCircuit) :=
  (c.outs.map (· + st.size), st.importState c)
@[expose] public def importOne (st : CombState) (c : CombCircuit) : Nat × CombState :=
  match st.importCircuit c with | (o :: _, st') => (o, st') | ([], st') => st'.const false
@[expose] public def ofBoolExpr (st : CombState) : BoolExpr → Nat × CombState
  | .const v => st.const v | .input i => st.input i
  | .not e => let (x, st) := st.ofBoolExpr e; st.not x
  | .and a b => let (x, st) := st.ofBoolExpr a; let (y, st) := st.ofBoolExpr b; st.and x y
  | .or a b => let (x, st) := st.ofBoolExpr a; let (y, st) := st.ofBoolExpr b; st.or x y
  | .xor a b => let (x, st) := st.ofBoolExpr a; let (y, st) := st.ofBoolExpr b; st.xor x y
  | .ite c t f => let (wc, st) := st.ofBoolExpr c; let (wt, st) := st.ofBoolExpr t
    let (wf, st) := st.ofBoolExpr f; st.ite wc wt wf
end CombState
@[expose] public def CombCircuit.build (f : CombState → Nat × CombState) (initIn : Nat := 0) :
    CombCircuit :=
  let (o, st) := f { numInputs := initIn }; ⟨st.numInputs, st.nodesRev.reverse, [o]⟩
@[expose] public def BoolExpr.toCombCircuit (e : BoolExpr) := CombCircuit.build (·.ofBoolExpr e)
@[expose] public def CombCircuit.const (v : Bool) : CombCircuit := ⟨0, [.const v], [0]⟩
@[expose] public def CombCircuit.input (idx : Nat) : CombCircuit := ⟨idx + 1, [.input idx], [0]⟩
@[expose] public def CombCircuit.not (a : CombCircuit) :=
  CombCircuit.build fun st => let (x, st) := st.importOne a; st.not x
@[expose] public def CombCircuit.binOp (op : CombState → Nat → Nat → Nat × CombState)
    (a b : CombCircuit) : CombCircuit := CombCircuit.build fun st =>
  let (x, st) := st.importOne a; let (y, st) := st.importOne b; op st x y
@[expose] public def CombCircuit.and := CombCircuit.binOp CombState.and
@[expose] public def CombCircuit.or := CombCircuit.binOp CombState.or
@[expose] public def CombCircuit.xor := CombCircuit.binOp CombState.xor
@[expose] public def CombCircuit.ite (c t f : CombCircuit) : CombCircuit := CombCircuit.build
  fun st => let (wc, st) := st.importOne c; let (wt, st) := st.importOne t
    let (wf, st) := st.importOne f; st.ite wc wt wf

/-! ## Part B.1: Verified Linear-Size AIG Lowering (`lowerToAig`) -/
@[expose] public def lowerNodeToAig (g : Aig) (lits : Array UInt32) :
    CombNode → Except String (Aig × Array UInt32)
  | .const false => .ok (g, lits.push 0) | .const true => .ok (g, lits.push 1)
  | .input idx => if 2 * (idx + 1) < 4294967296 then
      .ok (g, lits.push (UInt32.ofNat (2 * (idx + 1)))) else .error "AIG input cap exceeded"
  | .not a => .ok (g, lits.push ((lits.getD a 0) ^^^ 1))
  | .and a b => match emitAnd g (lits.getD a 0) (lits.getD b 0) with
    | .error e => .error e | .ok (g', l) => .ok (g', lits.push l)
@[expose] public def lowerNodesToAig (g : Aig) (lits : Array UInt32) :
    List CombNode → Except String (Aig × Array UInt32)
  | [] => .ok (g, lits)
  | nd :: rest => do let (g', lits') ← lowerNodeToAig g lits nd; lowerNodesToAig g' lits' rest
@[expose] public def CombCircuit.lowerToAig (c : CombCircuit) (nPi : Nat := c.numInputs) :
    Except String (Aig × List UInt32) := do
  if !(2 * (nPi + 1) < 4294967296) then .error "AIG atom capacity exceeded"
  let (g', lits) ← lowerNodesToAig { A := nPi, nodes := #[] } #[] c.nodes
  .ok (g', c.outs.map (fun o => lits.getD o 0))
private theorem getD_push_lt_cc {α : Type} (xs : Array α) (x d : α) {k : Nat} (hk : k < xs.size) :
    (xs.push x).getD k d = xs.getD k d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hk, Array.getElem?_eq_getElem hk]
private theorem getD_push_eq_cc {α : Type} (xs : Array α) (x d : α) :
    (xs.push x).getD xs.size d = x := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push_size, Option.getD_some]
private theorem evalLit_atom_u32_cc (g : Aig) (ρ : Nat → Bool) {k : Nat} (hk1 : 1 ≤ k)
    (hk2 : k ≤ g.A) (hb : 2 * k < 4294967296) : g.evalLit ρ (UInt32.ofNat (2 * k)) = ρ k := by
  have hand : (UInt32.ofNat (2 * k) &&& 1) = 0 := UInt32.eq_of_toBitVec_eq <| BitVec.eq_of_toNat_eq
    (by rw [UInt32.toNat_toBitVec, UInt32.toNat_and, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb,
      show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.mul_mod_right]; rfl)
  unfold Aig.evalLit; rw [lsr1_ofNat2_cc hb, hand, Aig.evalNode_atom g ρ hk1 hk2]
  cases ρ k <;> rfl
private def WiresMatch (g : Aig) (lits : Array UInt32) (vals : Array Bool) (ρ : Nat → Bool) :=
  g.Wf ∧ lits.size = vals.size ∧ ∀ k < vals.size,
    LitOk g (lits.getD k 0) ∧ g.evalLit ρ (lits.getD k 0) = vals.getD k false
private theorem wiresMatch_step {g g' : Aig} {lits : Array UInt32} {vals : Array Bool}
    {ρ : Nat → Bool} {outLit : UInt32} {newVal : Bool} (hm : WiresMatch g lits vals ρ)
    (hExt : g ≤ g') (hwf' : g'.Wf) (hOutBd : LitOk g' outLit)
    (hOutEq : g'.evalLit ρ outLit = newVal) :
    WiresMatch g' (lits.push outLit) (vals.push newVal) ρ := by
  rcases hm with ⟨_, hsz, hmap⟩; refine ⟨hwf', by simp only [Array.size_push, hsz], fun k hk => ?_⟩
  simp only [Array.size_push] at hk; by_cases hlt : k < vals.size
  · have hmK := hmap k hlt
    rw [getD_push_lt_cc lits outLit 0 (hsz ▸ hlt), getD_push_lt_cc vals newVal false hlt]
    exact ⟨ext_lt hExt hmK.1, by rw [Aig.evalLit_extend_node hExt hmK.1, hmK.2]⟩
  · have heq : k = vals.size := Nat.eq_of_le_of_lt_succ (Nat.not_lt.mp hlt) hk
    subst heq; rw [← hsz, getD_push_eq_cc, hsz, getD_push_eq_cc]; exact ⟨hOutBd, hOutEq⟩
private theorem lowerNodeToAig_spec {g g' : Aig} {lits lits' : Array UInt32} {vals : Array Bool}
    {ρ : Nat → Bool} {numInputs : Nat} {nd : CombNode} (hm : WiresMatch g lits vals ρ)
    (hA : numInputs ≤ g.A) (hcap : 2 * (g.A + 1) < 4294967296)
    (hwfNd : nd.checkWf numInputs vals.size = true)
    (h : lowerNodeToAig g lits nd = .ok (g', lits')) :
    g ≤ g' ∧ g'.nodes.size ≤ g.nodes.size + 1 ∧
      WiresMatch g' lits' (vals.push (nd.evalAt vals (fun k => ρ (k + 1)))) ρ := by
  have hwfG := hm.1; have hmap := hm.2.2; cases nd with
  | const v =>
    unfold lowerNodeToAig at h
    cases v <;> (simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩)
    · exact ⟨Aig.extends_rfl g, Nat.le_succ _, wiresMatch_step hm (Aig.extends_rfl g) hwfG
        (litOk_zero g) (Aig.evalLit_zero g _)⟩
    · exact ⟨Aig.extends_rfl g, Nat.le_succ _, wiresMatch_step hm (Aig.extends_rfl g) hwfG
        (litOk_one g) (Aig.evalLit_one g _)⟩
  | input idx =>
    simp only [CombNode.checkWf, decide_eq_true_eq] at hwfNd
    have hbd : 2 * (idx + 1) < 4294967296 := by omega
    unfold lowerNodeToAig at h
    simp only [hbd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, Nat.le_succ _, wiresMatch_step hm (Aig.extends_rfl g) hwfG
      (by simp only [LitOk]; rw [lsr1_ofNat2_cc hbd]; omega)
      (evalLit_atom_u32_cc g ρ (k := idx + 1) (Nat.le_add_left 1 _) (by omega) hbd)⟩
  | not a =>
    simp only [CombNode.checkWf, decide_eq_true_eq] at hwfNd
    unfold lowerNodeToAig at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; have ha := hmap a hwfNd
    exact ⟨Aig.extends_rfl g, Nat.le_succ _, wiresMatch_step hm (Aig.extends_rfl g) hwfG
      (lsr1_xor_one_lt_cc ha.1) (by rw [Aig.evalLit_xor_one, ha.2]; rfl)⟩
  | and a b =>
    simp only [CombNode.checkWf, Bool.and_eq_true, decide_eq_true_eq] at hwfNd
    unfold lowerNodeToAig at h; cases hr : emitAnd g (lits.getD a 0) (lits.getD b 0) with
    | error _ => simp only [hr] at h; cases h
    | ok _ =>
      simp only [hr, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have ha := hmap a hwfNd.1; have hb := hmap b hwfNd.2
      have hs := emitAnd_spec_cc ha.1 hb.1 hr; have hp := hs.2 hwfG
      exact ⟨hs.1.1, hs.1.2.1, wiresMatch_step hm hs.1.1 hp.1 hs.1.2.2
        (by rw [hp.2 ρ, ha.2, hb.2]; rfl)⟩
private theorem lowerNodesToAig_spec {g g' : Aig} {lits lits' : Array UInt32} {vals : Array Bool}
    {ρ : Nat → Bool} {numInputs : Nat} {nds : List CombNode} (hm : WiresMatch g lits vals ρ)
    (hA : numInputs ≤ g.A) (hcap : 2 * (g.A + 1) < 4294967296)
    (hwfNds : checkCombNodesWf numInputs vals.size nds = true)
    (h : lowerNodesToAig g lits nds = .ok (g', lits')) :
    g ≤ g' ∧ g'.nodes.size ≤ g.nodes.size + nds.length ∧ WiresMatch g' lits'
      (nds.foldl (fun acc nd => acc.push (nd.evalAt acc (fun k => ρ (k + 1)))) vals) ρ := by
  induction nds generalizing g lits vals with
  | nil =>
    simp only [lowerNodesToAig, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨Aig.extends_rfl g, Nat.le_refl _, hm⟩
  | cons _ _ ih =>
    unfold lowerNodesToAig at h; simp only [checkCombNodesWf, Bool.and_eq_true] at hwfNds
    obtain ⟨_, h1, h⟩ := ex_bind h; have hs1 := lowerNodeToAig_spec hm hA hcap hwfNds.1 h1
    have hs2 := ih hs1.2.2 (hs1.1.1 ▸ hA) (hs1.1.1 ▸ hcap)
      (by simp only [Array.size_push]; exact hwfNds.2) h
    exact ⟨Aig.extends_trans hs1.1 hs2.1,
      by simp only [List.length_cons]; have := hs1.2.1; have := hs2.2.1; omega, hs2.2.2⟩
private theorem foldl_push_size {α : Type} (f : Array α → CombNode → α) (nds : List CombNode)
    (acc : Array α) :
    (nds.foldl (fun a nd => a.push (f a nd)) acc).size = acc.size + nds.length := by
  induction nds generalizing acc with
  | nil => exact (Nat.add_zero acc.size).symm
  | cons _ _ ih =>
    simp only [List.foldl_cons, List.length_cons, ih, Array.size_push]
    exact Nat.add_right_comm acc.size 1 _
private theorem lowerToAig_core_spec {c : CombCircuit} {nPi : Nat} {g : Aig} {outs : List UInt32}
    (hwf : c.checkWf = true) (hnPi : c.numInputs ≤ nPi) (h : c.lowerToAig nPi = .ok (g, outs))
    (ρ : Nat → Bool) : g.Wf ∧ g.A = nPi ∧ g.nodes.size ≤ c.nodes.length ∧
      outs.length = c.outs.length ∧ (∀ l ∈ outs, LitOk g l) ∧ ∀ i < c.outs.length,
        g.evalLit ρ (outs.getD i 0) = c.evalOut (fun k => ρ (k + 1)) i := by
  unfold CombCircuit.lowerToAig at h; split at h
  · simp only [bind, Except.bind, reduceCtorEq] at h
  · next hnot =>
    have hnot' : 2 * (nPi + 1) < 4294967296 := of_not_decide_eq_false hnot
    simp only [bind, Except.bind] at h; obtain ⟨p, hl, h⟩ := ex_bind h; rcases h with ⟨rfl, rfl⟩
    simp only [CombCircuit.checkWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    have hs := lowerNodesToAig_spec (vals := #[]) (ρ := ρ)
      ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      hnPi hnot' hwf.1 hl
    have hSz := foldl_push_size (fun a nd => nd.evalAt a (fun k => ρ (k + 1))) c.nodes #[]
    simp only [Array.size_empty, Nat.zero_add] at hSz
    refine ⟨hs.2.2.1, hs.1.1.symm, Nat.zero_add c.nodes.length ▸ hs.2.1,
      by rw [List.length_map], fun l hm => ?_, fun i hi => ?_⟩
    · simp only [List.mem_map] at hm; rcases hm with ⟨o, ho, rfl⟩
      exact (hs.2.2.2.2 o (hSz ▸ hwf.2 o ho)).1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
        Option.map_some, Option.getD_some, CombCircuit.evalOut, CombCircuit.evalNodes]
      exact (hs.2.2.2.2 c.outs[i] (hSz ▸ hwf.2 _ (List.getElem_mem hi))).2
public theorem lowerToAig_size_le {c : CombCircuit} {nPi : Nat} {g : Aig} {outs : List UInt32}
    (hwf : c.checkWf = true) (hnPi : c.numInputs ≤ nPi) (h : c.lowerToAig nPi = .ok (g, outs)) :
    g.nodes.size ≤ c.nodes.length := (lowerToAig_core_spec hwf hnPi h (fun _ => false)).2.2.1
private theorem emitAnd_ok_cc (g : Aig) (lhs rhs : UInt32)
    (hbd : 2 * (g.A + 1 + g.nodes.size) < 4294967296) :
    ∃ g' l, emitAnd g lhs rhs = .ok (g', l) ∧ g'.A = g.A ∧ g'.nodes.size ≤ g.nodes.size + 1 := by
  unfold emitAnd; repeat (first | exact ⟨g, _, rfl, rfl, Nat.le_succ _⟩ |
    exact ⟨_, _, rfl, rfl, by rw [Array.size_push]; exact Nat.le_refl _⟩ | (exfalso; omega) | split)
private theorem lowerNodesToAig_ok_of_wf : ∀ (nds : List CombNode) (g : Aig)
    (lits : Array UInt32) (nPi lim : Nat), nPi ≤ g.A →
    2 * (g.A + 1 + g.nodes.size + nds.length) < 4294967296 → checkCombNodesWf nPi lim nds = true →
    ∃ g' lits', lowerNodesToAig g lits nds = .ok (g', lits')
  | [], g, lits, _, _, _, _, _ => ⟨g, lits, rfl⟩
  | nd :: rest, g, lits, nPi, lim, hA, hbd, hwf => by
    simp only [checkCombNodesWf, Bool.and_eq_true] at hwf
    have hnd : ∃ g1 lits1, lowerNodeToAig g lits nd = .ok (g1, lits1) ∧
        g1.A = g.A ∧ g1.nodes.size ≤ g.nodes.size + 1 := by
      cases nd with
      | const v => cases v <;> exact ⟨g, _, rfl, rfl, by omega⟩
      | not _ => exact ⟨g, _, rfl, rfl, by omega⟩
      | input idx =>
        simp only [CombNode.checkWf, decide_eq_true_eq] at hwf
        have hlt : 2 * (idx + 1) < 4294967296 := by omega
        exact ⟨g, lits.push (UInt32.ofNat (2 * (idx + 1))),
          by simp only [lowerNodeToAig, hlt, ↓reduceIte], rfl, by omega⟩
      | and a b =>
        obtain ⟨g', l, he, hA', hsz'⟩ := emitAnd_ok_cc g (lits.getD a 0) (lits.getD b 0)
          (by simp only [List.length_cons] at hbd; omega)
        exact ⟨g', lits.push l, by simp only [lowerNodeToAig, he], hA', hsz'⟩
    obtain ⟨g1, lits1, hl1, hA1, _⟩ := hnd
    obtain ⟨g2, lits2, hl2⟩ := lowerNodesToAig_ok_of_wf rest g1 lits1 nPi (lim + 1)
      (hA1 ▸ hA) (by simp only [List.length_cons] at hbd; omega) hwf.2
    exact ⟨g2, lits2, by simp only [lowerNodesToAig, bind, Except.bind, hl1, hl2]⟩
public theorem lowerToAig_ok_of_wf {c : CombCircuit} (nPi : Nat) (hwf : c.checkWf = true)
    (hnPi : c.numInputs ≤ nPi) (hbd : 2 * (nPi + 1 + c.nodes.length) < 4294967296) :
    ∃ g outs, c.lowerToAig nPi = .ok (g, outs) := by
  simp only [CombCircuit.checkWf, Bool.and_eq_true] at hwf
  obtain ⟨g', lits', hl⟩ := lowerNodesToAig_ok_of_wf c.nodes { A := nPi, nodes := #[] } #[]
    c.numInputs 0 hnPi hbd hwf.1
  exact ⟨g', c.outs.map (fun o => lits'.getD o 0),
    by simp only [CombCircuit.lowerToAig,
      not_decide_eq_false_of (by omega : 2 * (nPi + 1) < 4294967296),
      Bool.false_eq_true, ↓reduceIte, bind, Except.bind, hl]⟩
public theorem lowerToAig_wf {c : CombCircuit} {nPi : Nat} {g : Aig} {outs : List UInt32}
    (hwf : c.checkWf = true) (hnPi : c.numInputs ≤ nPi) (h : c.lowerToAig nPi = .ok (g, outs)) :
    g.Wf ∧ g.A = nPi ∧ outs.length = c.outs.length ∧
      ∀ l ∈ outs, (l >>> 1).toNat < g.A + 1 + g.nodes.size :=
  let hc := lowerToAig_core_spec hwf hnPi h (fun _ => false)
  ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
public theorem lowerToAig_evalLit {c : CombCircuit} {nPi : Nat} {g : Aig} {outs : List UInt32}
    (hwf : c.checkWf = true) (hnPi : c.numInputs ≤ nPi) (h : c.lowerToAig nPi = .ok (g, outs))
    (ρ : Nat → Bool) (i : Nat) (hi : i < c.outs.length) :
    g.evalLit ρ (outs.getD i 0) = c.evalOut (fun k => ρ (k + 1)) i :=
  (lowerToAig_core_spec hwf hnPi h ρ).2.2.2.2.2 i hi

/-! ## Part B.2: Composable Bitvector Circuit DSL (`BvExpr`) -/
public structure BvExpr (w : Nat) where
  circuit : CombCircuit
  outs_length : circuit.outs.length = w
@[expose] public def BvExpr.evalBv {w : Nat} (c : BvExpr w) (ρ : Nat → Bool) : BitVec w :=
  let vals := c.circuit.evalNodes ρ
  (BitVec.ofBoolListLE (c.circuit.outs.map (vals.getD · false))).cast
    (by rw [List.length_map, c.outs_length])
@[expose] public def BvExpr.checkWf {w : Nat} (c : BvExpr w) : Bool := c.circuit.checkWf
@[expose] public def BvExpr.lowerToAig {w : Nat} (c : BvExpr w)
    (nPi : Nat := c.circuit.numInputs) := c.circuit.lowerToAig nPi
public theorem BvExpr.evalBv_getLsbD {w : Nat} (c : BvExpr w) (ρ : Nat → Bool) {i : Nat}
    (hi : i < w) : (c.evalBv ρ).getLsbD i = c.circuit.evalOut ρ i := by
  simp only [BvExpr.evalBv, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (c.outs_length ▸ hi),
    Option.map_some, Option.getD_some, CombCircuit.evalOut]
public theorem BvExpr.lowerToAig_evalBv {w : Nat} (c : BvExpr w) {nPi : Nat} {g : Aig}
    {outs : List UInt32} (hwf : c.checkWf = true) (hnPi : c.circuit.numInputs ≤ nPi)
    (h : c.lowerToAig nPi = .ok (g, outs)) (ρ : Nat → Bool) :
    (BitVec.ofBoolListLE (outs.map fun l => g.evalLit ρ l)).cast
      (by rw [List.length_map, (lowerToAig_wf hwf hnPi h).2.2.1, c.outs_length]) =
    c.evalBv (fun k => ρ (k + 1)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hiO : i < c.circuit.outs.length := by rw [c.outs_length]; exact hi
  rw [c.evalBv_getLsbD _ hi, ← lowerToAig_evalLit hwf hnPi h ρ i hiO]
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem ((lowerToAig_wf hwf hnPi h).2.2.1 ▸ hiO),
    Option.map_some, Option.getD_some]
public abbrev BvWire (w : Nat) : Type := { xs : List Nat // xs.length = w }
@[expose] public def BvExpr.build (w : Nat) (f : CombState → BvWire w × CombState)
    (initInputs : Nat := 0) : BvExpr w := let (ws, st) := f { numInputs := initInputs }
  ⟨{ numInputs := st.numInputs, nodes := st.nodesRev.reverse, outs := ws.1 }, ws.2⟩
namespace BvWire
@[expose] public def ofIdx (w : Nat) (f : Nat → CombState → Nat × CombState) (st : CombState)
    (off : Nat := 0) : BvWire w × CombState := match w with
  | 0 => (⟨[], rfl⟩, st)
  | k + 1 => let (x, st) := f off st
    let (xs, st) := ofIdx k f st (off + 1); (⟨x :: xs.1, by rw [List.length_cons, xs.2]⟩, st)
@[expose] public def importBv {w : Nat} (st : CombState) (c : BvExpr w) : BvWire w × CombState :=
  (⟨c.circuit.outs.map (· + st.size), by rw [List.length_map, c.outs_length]⟩,
    st.importState c.circuit)
@[expose] public def bit {w : Nat} (st : CombState) (x : BvWire w) (i : Nat) : Nat × CombState :=
  match x.1[i]? with | some v => (v, st) | none => st.const false
@[expose] public def const {w : Nat} (st : CombState) (v : BitVec w) : BvWire w × CombState :=
  ofIdx w (fun i s => s.const (v.getLsbD i)) st
@[expose] public def input (offset w : Nat) (st : CombState) : BvWire w × CombState :=
  ofIdx w (fun i s => s.input (offset + i)) st
@[expose] public def not {w : Nat} (st : CombState) (x : BvWire w) : BvWire w × CombState :=
  ofIdx w (fun i s => let (xi, s) := bit s x i; s.not xi) st
@[expose] public def zipWith {w : Nat} (op : CombState → Nat → Nat → Nat × CombState)
    (st : CombState) (x y : BvWire w) : BvWire w × CombState :=
  ofIdx w (fun i s => let (xi, s) := bit s x i; let (yi, s) := bit s y i; op s xi yi) st
@[expose] public def mux {w : Nat} (c : Nat) (st : CombState) (t f : BvWire w) :=
  ofIdx w (fun i s => let (ti, s) := bit s t i; let (fi, s) := bit s f i; s.ite c ti fi) st
@[expose] public def fullAdder (st : CombState) (a b cin : Nat) : (Nat × Nat) × CombState :=
  let (axb, st) := st.xor a b; let (sum, st) := st.xor axb cin; let (ab, st) := st.and a b
  let (caxb, st) := st.and cin axb; let (cout, st) := st.or ab caxb; ((sum, cout), st)
@[expose] public def rippleAddAux : (k : Nat) → (Nat → Nat) → (Nat → Nat) → Nat →
    CombState → BvWire k × CombState
  | 0, _, _, _, st => (⟨[], rfl⟩, st)
  | k + 1, a, b, cin, st => let ((s, c'), st) := fullAdder st (a 0) (b 0) cin
    let (rest, st) := rippleAddAux k (a <| · + 1) (b <| · + 1) c' st
    (⟨s :: rest.1, by rw [List.length_cons, rest.2]⟩, st)
@[expose] public def addRipple {w : Nat} (st : CombState) (x y : BvWire w)
    (cinVal : Bool := false) := let (c0, st0) := st.const cinVal
  let getB (v : BvWire w) (i : Nat) := v.1.getD i c0; rippleAddAux w (getB x) (getB y) c0 st0
@[expose] public def gpInit {w : Nat} (x y : BvWire w) (off : Nat) :
    Nat → CombState → List (Nat × Nat) × CombState
  | 0, st => ([], st)
  | k + 1, st => let (ai, st) := bit st x off; let (bi, st) := bit st y off
    let (g, st) := st.and ai bi; let (p, st) := st.or ai bi
    let (rest, st) := gpInit x y (off + 1) k st; ((g, p) :: rest, st)
@[expose] public def prefixRow (stride idx : Nat) (orig : List (Nat × Nat)) :
    List (Nat × Nat) → CombState → List (Nat × Nat) × CombState
  | [], st => ([], st)
  | (gh, ph) :: rest, st => let (v, st) := if stride ≤ idx then
        let (gl, pl) := orig.getD (idx - stride) (0, 0); let (phgl, st) := st.and ph gl
        let (g', st) := st.or gh phgl; let (p', st) := st.and ph pl; ((g', p'), st)
      else ((gh, ph), st)
    let (tl, st) := prefixRow stride (idx + 1) orig rest st; (v :: tl, st)
@[expose] public def koggeStoneRounds (w : Nat) :
    Nat → Nat → List (Nat × Nat) → CombState → List (Nat × Nat) × CombState
  | fuel + 1, stride, gp, st => if ¬ stride < w then (gp, st) else
    let (gp', st) := prefixRow stride 0 gp gp st; koggeStoneRounds w fuel (2 * stride) gp' st
  | 0, _, gp, st => (gp, st)
@[expose] public def addCla {w : Nat} (st : CombState) (x y : BvWire w) : BvWire w × CombState :=
  if w == 0 then const st (BitVec.ofNat w 0) else
    let (c0, st) := st.const false; let (gp0, st) := gpInit x y 0 w st
    let (gpPref, st) := koggeStoneRounds w w 1 gp0 st
    ofIdx w (fun i s => let (xi, s) := bit s x i; let (yi, s) := bit s y i
      let ci := if i == 0 then c0 else (gpPref.getD (i - 1) (0, 0)).1
      let (t, s) := s.xor yi ci; s.xor xi t) st
@[expose] public def sub {w : Nat} (st : CombState) (x y : BvWire w) : BvWire w × CombState :=
  let (ny, st) := not st y; addRipple st x ny true
@[expose] public def foldRange {α : Type} (off : Nat) :
    Nat → α → (Nat → α → CombState → α × CombState) → CombState → α × CombState
  | 0, acc, _, st => (acc, st)
  | k + 1, acc, f, st => let (acc', st') := f off acc st; foldRange (off + 1) k acc' f st'
@[expose] public def eq {w : Nat} (st : CombState) (x y : BvWire w) : Nat × CombState :=
  let (acc0, st) := st.const true; foldRange 0 w acc0 (fun i acc s => let (xi, s) := bit s x i
    let (yi, s) := bit s y i; let (df, s) := s.xor xi yi; let (e, s) := s.not df; s.and acc e) st
@[expose] public def ult {w : Nat} (st : CombState) (x y : BvWire w) : Nat × CombState :=
  let (b0, st) := st.const false; foldRange 0 w b0 (fun i b s => let (xi, s) := bit s x i
    let (yi, s) := bit s y i; let (df, s) := s.xor xi yi; s.ite df yi b) st
@[expose] public def partialProdRow {w : Nat} (st : CombState) (z : Nat) (x y : BvWire w)
    (j : Nat) := let (bj, st) := bit st y j
  ofIdx w (fun i s => if i < j then (z, s) else let (xi, s) := bit s x (i - j); s.and xi bj) st
@[expose] public def mulShiftAdd {w : Nat} (st : CombState) (x y : BvWire w) :=
  let (z, st) := st.const false; let (acc0, st) := const st (BitVec.ofNat w 0)
  foldRange 0 w acc0 (fun j acc s =>
    let (row, s) := partialProdRow s z x y j; addRipple s acc row) st
@[expose] public def csaAux : (k : Nat) → (Nat → Nat) → (Nat → Nat) → (Nat → Nat) → Nat →
    CombState → (BvWire k × BvWire k) × CombState
  | 0, _, _, _, _, st => ((⟨[], rfl⟩, ⟨[], rfl⟩), st)
  | k + 1, a, b, c, p, st => let ((si, cout), st) := fullAdder st (a 0) (b 0) (c 0)
    let ((ss, cs), st) := csaAux k (a <| · + 1) (b <| · + 1) (c <| · + 1) cout st
    ((⟨si :: ss.1, by rw [List.length_cons, ss.2]⟩, ⟨p :: cs.1, by rw [List.length_cons, cs.2]⟩),
      st)
@[expose] public def mulArray {w : Nat} (st : CombState) (x y : BvWire w) : BvWire w × CombState :=
  if w == 0 then const st (BitVec.ofNat w 0) else
    let (z, st) := st.const false; let (sum0, st) := const st (BitVec.ofNat w 0)
    let ((sumW, carryW), st) := foldRange 0 w (sum0, sum0) (fun j (sW, cW) st0 =>
      let (row, st0) := partialProdRow st0 z x y j; let g (v : BvWire w) (i : Nat) := v.1.getD i z
      csaAux w (g sW) (g cW) (g row) z st0) st; addCla st sumW carryW
@[expose] public def barrelShift (isLeft : Bool) {w : Nat} (st : CombState) (x s : BvWire w) :
    BvWire w × CombState :=
  let (z, st) := st.const false
  let ((cur, ah, _), st) := foldRange 0 w (x, z, 1) (fun j (cur, ah, amt) st0 =>
    let (sj, st0) := bit st0 s j; let ((cur', ah'), st0) := if amt < w then
        let (cur', st0) := ofIdx w (fun i st1 => let (cI, st1) := bit st1 cur i
          let (sh, st1) := if isLeft then if i < amt then (z, st1) else bit st1 cur (i - amt)
            else if i + amt < w then bit st1 cur (i + amt) else (z, st1)
          st1.ite sj sh cI) st0; ((cur', ah), st0)
      else let (ah', st0) := st0.or ah sj; ((cur, ah'), st0)
    ((cur', ah', 2 * amt), st0)) st
  let (nh, st) := st.not ah; ofIdx w (fun i s0 => let (c, s0) := bit s0 cur i; s0.and nh c) st
end BvWire
@[expose] public def bvConst {w : Nat} (v : BitVec w) : BvExpr w :=
  BvExpr.build w (BvWire.const · v)
@[expose] public def bvInput (offset w : Nat) : BvExpr w := BvExpr.build w (BvWire.input offset w)
@[expose] public def BvExpr.binOp {w : Nat}
    (f : CombState → BvWire w → BvWire w → BvWire w × CombState) (x y : BvExpr w) : BvExpr w :=
  BvExpr.build w fun st =>
    let (wx, st) := BvWire.importBv st x; let (wy, st) := BvWire.importBv st y; f st wx wy
@[expose] public def bvNot {w : Nat} (x : BvExpr w) : BvExpr w :=
  BvExpr.build w fun st => let (wx, st) := BvWire.importBv st x; BvWire.not st wx
@[expose] public def bvAnd {w : Nat} := @BvExpr.binOp w (BvWire.zipWith CombState.and)
@[expose] public def bvOr {w : Nat} := @BvExpr.binOp w (BvWire.zipWith CombState.or)
@[expose] public def bvXor {w : Nat} := @BvExpr.binOp w (BvWire.zipWith CombState.xor)
@[expose] public def bvAddRipple {w : Nat} := @BvExpr.binOp w (BvWire.addRipple · · · false)
@[expose] public def bvAdd {w : Nat} := @bvAddRipple w
@[expose] public def bvAddCla {w : Nat} := @BvExpr.binOp w BvWire.addCla
@[expose] public def bvSub {w : Nat} := @BvExpr.binOp w BvWire.sub
@[expose] public def BvExpr.cmpOp {w : Nat} (f : CombState → BvWire w → BvWire w → Nat × CombState)
    (x y : BvExpr w) : CombCircuit := CombCircuit.build fun st =>
  let (wx, st) := BvWire.importBv st x; let (wy, st) := BvWire.importBv st y; f st wx wy
@[expose] public def bvEq {w : Nat} := @BvExpr.cmpOp w BvWire.eq
@[expose] public def bvUlt {w : Nat} := @BvExpr.cmpOp w BvWire.ult
@[expose] public def bvMux {w : Nat} (c : CombCircuit) (t f : BvExpr w) : BvExpr w :=
  BvExpr.build w fun st => let (wc, st) := st.importOne c; let (wt, st) := BvWire.importBv st t
    let (wf, st) := BvWire.importBv st f; BvWire.mux wc st wt wf
@[expose] public def bvMul {w : Nat} := @BvExpr.binOp w BvWire.mulShiftAdd
@[expose] public def bvMulArray {w : Nat} := @BvExpr.binOp w BvWire.mulArray
@[expose] public def bvShl {w : Nat} := @BvExpr.binOp w (BvWire.barrelShift true)
@[expose] public def bvShr {w : Nat} := @BvExpr.binOp w (BvWire.barrelShift false)
@[expose] public def bvExtract {w : Nat} (lo w' : Nat) (x : BvExpr w) : BvExpr w' :=
  BvExpr.build w' fun st => let (wx, st) := BvWire.importBv st x
    BvWire.ofIdx w' (fun i s => BvWire.bit s wx (lo + i)) st
@[expose] public def bvConcat {w1 w2 : Nat} (hi : BvExpr w1) (lo : BvExpr w2) :
    BvExpr (w1 + w2) := BvExpr.build (w1 + w2) fun st => let (whi, st) := BvWire.importBv st hi
  let (wlo, st) := BvWire.importBv st lo
  (⟨wlo.1 ++ whi.1, by rw [List.length_append, wlo.2, whi.2, Nat.add_comm]⟩, st)
/-! ## Part B.3: One-Shot `CombCircuit` & `BvExpr` Theorems over `CecProc` -/
@[expose] public def combCircuitMiterProb (c0 c1 : CombCircuit) : CecProb :=
  match c0.lowerToAig (max c0.numInputs c1.numInputs),
      c1.lowerToAig (max c0.numInputs c1.numInputs) with
  | .ok (g0, outs0), .ok (g1, outs1) => combMiterProb g0 outs0 g1 outs1
  | _, _ => { orig := { A := 0, nodes := #[] }, outs := [] }
@[expose] public def combCircuitMiterBytes (c0 c1 : CombCircuit) :=
  encodeCecProbOf (combCircuitMiterProb c0 c1)
@[expose] public def checkCombCircuitPairWf (c0 c1 : CombCircuit) : Bool :=
  c0.checkWf && c1.checkWf && decide (1 ≤ c0.outs.length) && decide (c0.outs.length ≤ cecMaxOut) &&
    (c0.outs.length == c1.outs.length) &&
    decide (max c0.numInputs c1.numInputs + 1 + c0.nodes.length + c1.nodes.length < cecMaxNodes)
private def bvMiterProb {w : Nat} (c0 c1 : BvExpr w) : CecProb :=
  combCircuitMiterProb c0.circuit c1.circuit
@[expose] public def bvMiterBytes {w : Nat} (c0 c1 : BvExpr w) : List UInt8 :=
  combCircuitMiterBytes c0.circuit c1.circuit
@[expose] public def checkBvPairWf {w : Nat} (c0 c1 : BvExpr w) : Bool :=
  checkCombCircuitPairWf c0.circuit c1.circuit
private theorem elim_checkCombCircuitPairWf {c0 c1 : CombCircuit}
    (h : checkCombCircuitPairWf c0 c1 = true) :
    c0.checkWf = true ∧ c1.checkWf = true ∧ c0.outs.length = c1.outs.length ∧ ∃ g0 outs0 g1 outs1,
      c0.lowerToAig (max c0.numInputs c1.numInputs) = .ok (g0, outs0) ∧
      c1.lowerToAig (max c0.numInputs c1.numInputs) = .ok (g1, outs1) ∧
      CombMiterWf g0 g1 outs0 outs1 := by
  unfold checkCombCircuitPairWf at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hwf0, hwf1⟩, hne⟩, hle⟩, hlen⟩, hbd⟩
  have hmax : cecMaxNodes = 0x04000000 := rfl; let n := max c0.numInputs c1.numInputs
  obtain ⟨g0, outs0, h0⟩ := lowerToAig_ok_of_wf n hwf0 (Nat.le_max_left _ _) (by omega)
  obtain ⟨g1, outs1, h1⟩ := lowerToAig_ok_of_wf n hwf1 (Nat.le_max_right _ _) (by omega)
  have hc0 := lowerToAig_core_spec hwf0 (Nat.le_max_left _ _) h0 (fun _ => false)
  have hc1 := lowerToAig_core_spec hwf1 (Nat.le_max_right _ _) h1 (fun _ => false)
  exact ⟨hwf0, hwf1, hlen, g0, outs0, g1, outs1, h0, h1, ⟨⟨hc0.1, hc1.1⟩,
    hc0.2.1.trans hc1.2.1.symm, by omega, ⟨by omega, by omega, by omega⟩,
    ⟨hc0.2.2.2.2.1, hc1.2.2.2.2.1⟩⟩⟩
private theorem comb_out_eval_aig {c0 c1 : CombCircuit} {g0 outs0 g1 outs1}
    (hwf0 : c0.checkWf = true) (hwf1 : c1.checkWf = true) (hoEq : c0.outs.length = c1.outs.length)
    (h0 : c0.lowerToAig (max c0.numInputs c1.numInputs) = .ok (g0, outs0))
    (h1 : c1.lowerToAig (max c0.numInputs c1.numInputs) = .ok (g1, outs1))
    (hlen : outs0.length = outs1.length) (ρ : Nat → Bool) {i : Nat} (hi : i < outs0.length) :
    i < c0.outs.length ∧ g0.evalLit ρ outs0[i] = c0.evalOut (fun k => ρ (k + 1)) i ∧
      g1.evalLit ρ outs1[i] = c1.evalOut (fun k => ρ (k + 1)) i := by
  have hiC : i < c0.outs.length := (lowerToAig_wf hwf0 (Nat.le_max_left _ _) h0).2.2.1 ▸ hi
  have he0 := lowerToAig_evalLit hwf0 (Nat.le_max_left _ _) h0 ρ i hiC
  have he1 := lowerToAig_evalLit hwf1 (Nat.le_max_right _ _) h1 ρ i (hoEq ▸ hiC)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some] at he0 he1
  exact ⟨hiC, he0, he1⟩
private theorem combCircuitMiterBytes_eq {c0 c1 : CombCircuit} {g0 outs0 g1 outs1}
    (h0 : c0.lowerToAig (max c0.numInputs c1.numInputs) = .ok (g0, outs0))
    (h1 : c1.lowerToAig (max c0.numInputs c1.numInputs) = .ok (g1, outs1)) :
    combCircuitMiterBytes c0 c1 = encodeCecProbOf (combMiterProb g0 outs0 g1 outs1) := by
  simp only [combCircuitMiterBytes, combCircuitMiterProb, h0, h1]
public theorem cecDom_combCircuitMiter_of_wf {w : Nat} {c0 c1 : CombCircuit} {hintsBs : List UInt8}
    (hcheck : checkCombCircuitPairWf c0 c1 = true)
    (hle : 20 + 8 * cecMaxNodes + 8 * cecMaxOut + hintsBs.length + w ≤ maxNativeArenaBytes) :
    cecDom w #[combCircuitMiterBytes c0 c1, hintsBs] = true := by
  obtain ⟨_, _, _, g0, _, g1, _, h0, h1, hw⟩ := elim_checkCombCircuitPairWf hcheck
  have := hw.hbd; have := hw.houts.2.1; rw [combCircuitMiterBytes_eq h0 h1]
  exact cecDom_combMiter_of_le (by omega)
public theorem cecDom_bvMiter_of_wf {workCap w : Nat} {c0 c1 : BvExpr w} {hintsBs : List UInt8}
    (hcheck : checkBvPairWf c0 c1 = true)
    (hle : 20 + 8 * cecMaxNodes + 8 * cecMaxOut + hintsBs.length + workCap ≤ maxNativeArenaBytes) :
    cecDom workCap #[bvMiterBytes c0 c1, hintsBs] = true := cecDom_combCircuitMiter_of_wf hcheck hle
public theorem cecProveCombEquivOfPost {c0 c1 : CombCircuit}
    (hcheck : checkCombCircuitPairWf c0 c1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[combCircuitMiterBytes c0 c1, hintsBs] ⟨cecAccept64, resOuts⟩) :
    ∀ (ρ : Nat → Bool) (i : Nat), i < c0.outs.length → c0.evalOut ρ i = c1.evalOut ρ i := by
  obtain ⟨hwf0, hwf1, hoEq, _, outs0, _, _, h0, h1, hw⟩ := elim_checkCombCircuitPairWf hcheck
  rw [combCircuitMiterBytes_eq h0 h1] at hpost; have heq := hw.equiv hpost; intro ρ i hi
  have hi0 : i < outs0.length := (lowerToAig_wf hwf0 (Nat.le_max_left _ _) h0).2.2.1 ▸ hi
  have ⟨_, he0, he1⟩ := comb_out_eval_aig hwf0 hwf1 hoEq h0 h1 hw.houts.2.2 (fun n => ρ (n - 1)) hi0
  exact he0.symm.trans ((heq (fun n => ρ (n - 1)) i hi0).trans he1)
public theorem cecProveBvEquivOfPost {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[bvMiterBytes c0 c1, hintsBs] ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, c0.evalBv ρ = c1.evalBv ρ := by
  intro ρ; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [c0.evalBv_getLsbD ρ hi, c1.evalBv_getLsbD ρ hi]
  exact cecProveCombEquivOfPost hcheck hpost ρ i (by rw [c0.outs_length]; exact hi)
public theorem cecProveBvEquiv {workCap w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[bvMiterBytes c0 c1, hintsBs] ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, c0.evalBv ρ = c1.evalBv ρ :=
  cecProveBvEquivOfPost hcheck (NativeProc.post_of_returns hret)
public theorem cecProveBvEquivOfSized {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (hsb0 : sb0.toList = bvMiterBytes c0 c1)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecAccept64, resOuts⟩) :
    ∀ ρ : Nat → Bool, c0.evalBv ρ = c1.evalBv ρ :=
  cecProveBvEquivOfPost hcheck (by rw [sizedInputs_pair, hsb0] at hpost; exact hpost)
private theorem bvMiter_bytes_eq_of_wf {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) :
    ∃ g0 o0 g1 o1, combCircuitMiterBytes c0.circuit c1.circuit =
      encodeCecProbOf (combMiterProb g0 o0 g1 o1) :=
  let ⟨_, _, _, g0, o0, g1, o1, h0, h1, _⟩ := elim_checkCombCircuitPairWf hcheck
  ⟨g0, o0, g1, o1, combCircuitMiterBytes_eq h0 h1⟩
public theorem cecProveBvEquivOfInterpBA {workCap fuel w : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm) {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {hintsBs : List UInt8}
    (hdom : cecDom workCap #[bvMiterBytes c0 c1, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) (inputsToByteArrays
      #[bvMiterBytes c0 c1, hintsBs]) fuel).toCallResult = .ok ⟨cecAccept64, #[]⟩) :
    ∀ ρ : Nat → Bool, c0.evalBv ρ = c1.evalBv ρ :=
  let ⟨_, _, _, _, hb⟩ := bvMiter_bytes_eq_of_wf hcheck
  cecProveBvEquiv hcheck (cec_interpReal_of_bytes r hdec hb hdom hrun)
public theorem cecProveCombNonEquivOfPost {c0 c1 : CombCircuit}
    (hcheck : checkCombCircuitPairWf c0 c1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[combCircuitMiterBytes c0 c1, hintsBs] ⟨cecSat64, resOuts⟩) :
    ∃ (ρ : Nat → Bool) (i : Nat), i < c0.outs.length ∧ c0.evalOut ρ i ≠ c1.evalOut ρ i := by
  obtain ⟨hwf0, hwf1, hoEq, _, _, _, _, h0, h1, hw⟩ := elim_checkCombCircuitPairWf hcheck
  rw [combCircuitMiterBytes_eq h0 h1] at hpost; obtain ⟨ρ, i, hi, hneOut⟩ := hw.nonequiv hpost
  have ⟨hiC, he0, he1⟩ := comb_out_eval_aig hwf0 hwf1 hoEq h0 h1 hw.houts.2.2 ρ hi
  exact ⟨fun k => ρ (k + 1), i, hiC, by rw [← he0, ← he1]; exact hneOut⟩
public theorem cecProveBvNonEquivOfPost {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hpost : cecPost #[bvMiterBytes c0 c1, hintsBs] ⟨cecSat64, resOuts⟩) :
    ∃ ρ : Nat → Bool, c0.evalBv ρ ≠ c1.evalBv ρ := by
  obtain ⟨ρ, i, hi, hne⟩ := cecProveCombNonEquivOfPost hcheck hpost; refine ⟨ρ, fun heq => hne ?_⟩
  have h := congrArg (fun v : BitVec w => v.getLsbD i) heq
  rwa [c0.evalBv_getLsbD ρ (c0.outs_length ▸ hi),
    c1.evalBv_getLsbD ρ (c0.outs_length ▸ hi)] at h
public theorem cecProveBvNonEquiv {workCap w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {hintsBs : List UInt8} {resOuts : NativeOutputs}
    (hret : (cecProc workCap).Returns #[bvMiterBytes c0 c1, hintsBs] ⟨cecSat64, resOuts⟩) :
    ∃ ρ : Nat → Bool, c0.evalBv ρ ≠ c1.evalBv ρ :=
  cecProveBvNonEquivOfPost hcheck (NativeProc.post_of_returns hret)
public theorem cecProveBvNonEquivOfSized {w : Nat} {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {sb0 sb1 : SizedBytes} {resOuts : NativeOutputs}
    (hsb0 : sb0.toList = bvMiterBytes c0 c1)
    (hpost : cecPost (sizedInputs #[sb0, sb1]) ⟨cecSat64, resOuts⟩) :
    ∃ ρ : Nat → Bool, c0.evalBv ρ ≠ c1.evalBv ρ :=
  cecProveBvNonEquivOfPost hcheck (by rw [sizedInputs_pair, hsb0] at hpost; exact hpost)
public theorem cecProveBvNonEquivOfInterpBA {workCap fuel w : Nat} (r : InterpRealization cecUnit)
    {fm : FlatModule} (hdec : decodeFlatModule r.flatNat = some fm) {c0 c1 : BvExpr w}
    (hcheck : checkBvPairWf c0 c1 = true) {hintsBs : List UInt8}
    (hdom : cecDom workCap #[bvMiterBytes c0 c1, hintsBs] = true)
    (hrun : (interpFlatCallBA fm "cec_check_bytes" (cecAbi workCap) (inputsToByteArrays
      #[bvMiterBytes c0 c1, hintsBs]) fuel).toCallResult = .ok ⟨cecSat64, #[]⟩) :
    ∃ ρ : Nat → Bool, c0.evalBv ρ ≠ c1.evalBv ρ :=
  let ⟨_, _, _, _, hb⟩ := bvMiter_bytes_eq_of_wf hcheck
  cecProveBvNonEquiv hcheck (cec_interpReal_of_bytes r hdec hb hdom hrun)

end LeanQbe.T.Examples.Native.CecCircuit
