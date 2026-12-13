/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Sundance.Tactic.EncodeSound
public import LeanQbe.T.Examples.Sundance.Tactic.Datatype
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Datatype axioms of the encoder model (`Sundance/Tactic/DatatypeSound.lean`)

`Goal.DtOk.encDtOk`: if the datatypes of `g` satisfy `DtLaws` in `c` (`Goal.DtOk`), then the model
`encModel c F g.dts` of every final encoder state `F` of `g` satisfies the SMT-LIB datatype axioms
`DtModelAxioms` of `g.dts` (the side condition `Goal.EncDtOk` of `encode_sound`).

Argument tuples of the model (`ArgsVal`) correspond to the tuples `HTup` of `DtLaws` by `tupOf`
(a bijection, inverse `argsOf`); applying the model's interpretation of a constructor is applying
its view `ctorView` (`apply_up_tupOf`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Sundance.Tactic

open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Sundance.Ref LeanQbe.T.Examples.Sundance.Spec
  LeanQbe.T.Examples.Cpc.SmtLib2

/-! ## Argument tuples -/

section Tup

variable {U : Nat → Type} (rank : (j : Nat) → U j → Nat)

/-- The goal tuple of an SMT argument tuple. -/
private def tupOf : (ss : List Srt) → ArgsVal Rat U U (ss.map Srt.toSmt) →
    HTup ((fieldsOf rank ss).map Sigma.fst)
  | [], _ => PUnit.unit
  | s :: ss, .cons x xs => (s.down x, tupOf ss xs)

/-- The SMT argument tuple of a goal tuple. -/
private def argsOf : (ss : List Srt) → HTup ((fieldsOf rank ss).map Sigma.fst) →
    ArgsVal Rat U U (ss.map Srt.toSmt)
  | [], _ => .nil
  | s :: ss, (x, xs) => .cons (s.up x) (argsOf ss xs)

/-- Component `i` of a goal tuple. -/
private def tupGet : (ss : List Srt) → HTup ((fieldsOf rank ss).map Sigma.fst) → (i : Nat) →
    (h : i < ss.length) → (ss[i]'h).carrier U
  | _ :: _, (x, _), 0, _ => x
  | _ :: ss, (_, xs), i + 1, h => tupGet ss xs i (Nat.lt_of_succ_lt_succ h)

private theorem srt_up_down {R : Type} (s : Srt) (x : Value R U U s.toSmt) :
    Srt.up (U := U) s (Srt.down s x) = x := by
  cases s <;> rfl

private theorem tupOf_argsOf : ∀ (ss : List Srt) (t : HTup ((fieldsOf rank ss).map Sigma.fst)),
    tupOf rank ss (argsOf rank ss t) = t
  | [], _ => rfl
  | s :: ss, (x, xs) => by
    show (s.down (s.up x), tupOf rank ss (argsOf rank ss xs)) = (x, xs)
    rw [Srt.down_up, tupOf_argsOf ss xs]; rfl

private theorem argsOf_tupOf : ∀ (ss : List Srt) (a : ArgsVal Rat U U (ss.map Srt.toSmt)),
    argsOf rank ss (tupOf rank ss a) = a
  | [], .nil => rfl
  | s :: ss, .cons x xs => by
    show ArgsVal.cons (s.up (s.down x)) (argsOf rank ss (tupOf rank ss xs)) = .cons x xs
    rw [srt_up_down, argsOf_tupOf ss xs]

private theorem tupOf_inj {ss : List Srt} {a b : ArgsVal Rat U U (ss.map Srt.toSmt)}
    (h : tupOf rank ss a = tupOf rank ss b) : a = b := by
  rw [← argsOf_tupOf rank ss a, h, argsOf_tupOf]

private theorem apply_up_tupOf : ∀ (ss : List Srt) {r : Srt} (v : FnSig.funCarrier U ss r)
    (xs : ArgsVal Rat U U (ss.map Srt.toSmt)),
    FunVal.apply (FnSig.up (R := Rat) ss r v) xs =
      r.up (Curry.app _ (toCurry rank ss r v) (tupOf rank ss xs))
  | [], _, _, .nil => rfl
  | s :: ss, _, f, .cons x xs => apply_up_tupOf ss (f (s.down x)) xs

private theorem argsValGet_tupOf : ∀ (ss : List Srt) (xs : ArgsVal Rat U U (ss.map Srt.toSmt))
    (i : Nat) (h : i < (ss.map Srt.toSmt).length),
    (⟨_, argsValGet xs ⟨i, h⟩⟩ : Σ σ, Value Rat U U σ) =
      ⟨(ss[i]'(List.length_map Srt.toSmt ▸ h)).toSmt,
        (ss[i]'(List.length_map Srt.toSmt ▸ h)).up
          (tupGet rank ss (tupOf rank ss xs) i (List.length_map Srt.toSmt ▸ h))⟩
  | s :: _, .cons x _, 0, _ => by
    show (⟨s.toSmt, x⟩ : Σ σ, Value Rat U U σ) = ⟨s.toSmt, s.up (s.down x)⟩
    rw [srt_up_down]
  | _ :: ss, .cons _ xs, i + 1, h => argsValGet_tupOf ss xs i (Nat.lt_of_succ_lt_succ h)

private theorem ranksLt_get :
    ∀ (ss : List Srt) (t : HTup ((fieldsOf rank ss).map Sigma.fst)) (n : Nat),
      RanksLt (fieldsOf rank ss) t n →
        ∀ i (h : i < ss.length), (ss[i]'h).rankOf rank (tupGet rank ss t i h) < n
  | _ :: _, (_, _), _, ⟨h1, _⟩, 0, _ => h1
  | _ :: ss, (_, xs), n, ⟨_, h2⟩, i + 1, _ => ranksLt_get ss xs n h2 i _

private theorem rank_of_sigma {s : Srt} {t : s.carrier U} {k : Nat} {x : U k}
    (h : (⟨.dt k, x⟩ : Σ σ, Value Rat U U σ) = ⟨s.toSmt, s.up t⟩) :
    rank k x = s.rankOf rank t := by
  cases s with
  | dt _ =>
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    cases h1; cases eq_of_heq h2; rfl
  | _ => cases (Sigma.mk.inj h).1

end Tup

private theorem selsView_get (c : Ctx) (rank : (j : Nat) → c.sorts.U j → Nat) (j : Nat) :
    ∀ (ss : List Srt) (sels : List Nat) (y : c.sorts.U j) (i : Nat) (h : i < ss.length)
      (sel : Nat), sels[i]? = some sel →
      tupGet rank ss (Sels.app _ (selsView c rank j ss sels) y) i h =
        c.funVal sel ⟨[.dt j], ss[i]'h⟩ y
  | _ :: _, _ :: _, _, 0, _, _, hs => by injection hs with hs; subst hs; rfl
  | _ :: ss, _ :: fs, y, i + 1, h, sel, hs =>
    selsView_get c rank j ss fs y i (Nat.lt_of_succ_lt_succ h) sel hs
  | _ :: _, [], _, _, _, _, hs => nomatch hs

private theorem cast_of_sigma {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort} {v : M.Val σ₁}
    {w : M.Val σ₂} (hs : (⟨σ₁, v⟩ : Σ σ, M.Val σ) = ⟨σ₂, w⟩) (h : σ₂ = σ₁) :
    castSortVal h w = v := by
  subst h; cases hs; rfl

private theorem sigma_of_cast {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort} {v : M.Val σ₁}
    {w : M.Val σ₂} (h : σ₁ = σ₂) (hc : castSortVal h v = w) :
    (⟨σ₂, w⟩ : Σ σ, M.Val σ) = ⟨σ₁, v⟩ := by
  subst h hc; rfl

/-! ## Goal side conditions -/

/-- Goals without datatypes satisfy `DtOk`. -/
public theorem Goal.dtOk_of_nil {g : Goal} (c : Ctx) (h : g.dts = []) : g.DtOk c :=
  ⟨fun _ _ => 0, by rw [h]; trivial⟩

private theorem DtsOk.mem {c : Ctx} {rank : (j : Nat) → c.sorts.U j → Nat} :
    ∀ {ds : List DtSpec}, DtsOk c rank ds → ∀ d ∈ ds, d.Ok c rank
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, d, .tail _ hd => DtsOk.mem hs d hd

private theorem dtsOk_ctor {g : Goal} (h : g.dtsOk = true) {d : DtSpec} (hd : d ∈ g.dts)
    {ct : CtorSpec} (hct : ct ∈ d.ctors) :
    g.funs[ct.fn]? = some ⟨ct.args, .dt d.slot⟩ ∧ selsOk g.funs d.slot ct.args ct.sels = true := by
  simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at h
  have := (h.1.1.1.2 d hd).2 ct hct
  simpa only [CtorSpec.ok, Bool.and_eq_true, decide_eq_true_eq] using this

private theorem selsOk_get {funs : List FnSig} {j : Nat} :
    ∀ {as : List Srt} {ss : List Nat}, selsOk funs j as ss = true →
      ∀ {i : Nat} {s : Nat}, ss[i]? = some s →
        ∃ h : i < as.length, funs[s]? = some ⟨[.dt j], as[i]'h⟩
  | _ :: _, _ :: _, h, 0, _, hs => by
    dsimp only [selsOk] at h
    obtain ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp h
    injection hs with hs; subst hs
    exact ⟨Nat.zero_lt_succ _, of_decide_eq_true h1⟩
  | _ :: _, _ :: _, h, i + 1, _, hs => by
    dsimp only [selsOk] at h
    obtain ⟨hi, he⟩ := selsOk_get (Bool.and_eq_true _ _ |>.mp h).2 (i := i) hs
    exact ⟨Nat.succ_lt_succ hi, he⟩
  | [], [], _, _, _, hs => nomatch hs
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => nomatch h

private theorem pairwise_ne {α : Type} {R : α → α → Prop} (hR : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | _ :: _, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']; exact h.1 b hb'
    · rw [hb']; exact hR (h.1 a ha')
    · exact pairwise_ne hR h.2 ha' hb' hab

/-! ## The datatype axioms -/

private theorem funSym_eq {g : Goal} (c : Ctx) {F : EncState} (hF : F.Small) (hi : F.Inv)
    (hfuns : ∀ f sig, g.funs[f]? = some sig → ∃ r, F.syms[f]? = some (SymEntry.mk (.fn f) sig r))
    (hok : g.dtsOk = true) {f : Nat} {sig : FnSig} (hf : g.funs[f]? = some sig)
    (hc : f < (dagToSig (F.dag g.dts)).funs.length) :
    ∃ hG : sig.toFunSig = (dagToSig (F.dag g.dts)).funs.get ⟨f, hc⟩,
      (encModel c F g.dts).symApply ⟨f, hc⟩ =
        FunVal.apply (castFun hG (FnSig.up (R := Rat) sig.args sig.ret (c.funVal f sig))) := by
  have hdt : sig.dtOk g.ds = true := by
    simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1.1.1.1.2 sig (List.mem_of_getElem? hf)
  obtain ⟨_, he⟩ := hfuns f sig hf
  obtain ⟨_, hG, hv⟩ := encModel_sym (c := c) hF hi he hdt
  exact ⟨hG, funext fun a => by dsimp only [Model.symApply]; rw [hv]; rfl⟩

/-- The datatype laws of `g` in `c` give the datatype axioms of `g.dts` in every encoder model. -/
public theorem Goal.DtOk.encDtOk {g : Goal} {c : Ctx} (h : g.DtOk c) : g.EncDtOk c := by
  intro F hF hi hfuns hok
  obtain ⟨rank, hrk⟩ := h
  have hfunsDt : ∀ sig ∈ g.funs, sig.dtOk g.ds = true := by
    simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1.1.1.1.2
  refine ⟨?_, ?_, ?_, ?_, ⟨rank, ?_⟩⟩
  · intro d hd x
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨cv, hcv, xs, hxs⟩ := (DtsOk.mem hrk d hdm).exhaustive x
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcv
    refine ⟨⟨ct.fn, ct.sels⟩, List.mem_map.mpr ⟨ct, hct, rfl⟩, ?_⟩
    obtain ⟨hf, _⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨_, he⟩ := hfuns _ _ hf
    obtain ⟨hc, _⟩ := funs_get (dts := g.dts) hF hi he (hfunsDt _ (List.mem_of_getElem? hf))
    obtain ⟨hG, hv⟩ := funSym_eq c hF hi hfuns hok hf hc
    unfold isCtorVal; refine ⟨hc, ?_⟩
    dsimp only; rw [hv]; clear hv
    revert hG; generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G; rintro rfl
    refine ⟨rfl, argsOf rank ct.args xs, ?_⟩
    exact (apply_up_tupOf rank ct.args (r := .dt d.slot) _ _).trans
      ((congrArg (ctorView c rank d.slot ct).app (tupOf_argsOf rank ct.args xs)).trans hxs)
  · intro d hd cc hcc hc
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcc
    obtain ⟨hf, _⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨hG, hv⟩ := funSym_eq c hF hi hfuns hok hf hc
    dsimp only; rw [hv]; clear hv
    revert hG; generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G; rintro rfl
    intro _ a₁ a₂ heq
    have heq' : (ctorView c rank d.slot ct).app (tupOf rank ct.args a₁) =
        (ctorView c rank d.slot ct).app (tupOf rank ct.args a₂) :=
      (apply_up_tupOf rank ct.args (r := .dt d.slot) _ a₁).symm.trans
        (heq.trans (apply_up_tupOf rank ct.args (r := .dt d.slot) _ a₂))
    have hsel := (DtsOk.mem hrk d hdm).selector _ (List.mem_map_of_mem hct)
    have h1 := hsel (tupOf rank ct.args a₁)
    rw [heq', hsel (tupOf rank ct.args a₂)] at h1
    exact tupOf_inj rank h1.symm
  · intro d hd c₁ hc₁m c₂ hc₂m hne hc₁ hr₁ a₁ hc₂ hr₂ a₂
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct₁, hct₁, rfl⟩ := List.mem_map.mp hc₁m
    obtain ⟨ct₂, hct₂, rfl⟩ := List.mem_map.mp hc₂m
    obtain ⟨hf₁, _⟩ := dtsOk_ctor hok hdm hct₁
    obtain ⟨hf₂, _⟩ := dtsOk_ctor hok hdm hct₂
    obtain ⟨hG₁, hv₁⟩ := funSym_eq c hF hi hfuns hok hf₁ hc₁
    obtain ⟨hG₂, hv₂⟩ := funSym_eq c hF hi hfuns hok hf₂ hc₂
    revert hr₁ a₁ hr₂ a₂; dsimp only; rw [hv₁, hv₂]; clear hv₁ hv₂
    revert hG₁ hG₂
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct₁.fn, hc₁⟩ = G₁
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct₂.fn, hc₂⟩ = G₂
    rintro rfl rfl a₁ _ a₂ _ heq
    have heq' : (ctorView c rank d.slot ct₁).app (tupOf rank ct₁.args a₁) =
        (ctorView c rank d.slot ct₂).app (tupOf rank ct₂.args a₂) :=
      (apply_up_tupOf rank ct₁.args (r := .dt d.slot) _ a₁).symm.trans
        (heq.trans (apply_up_tupOf rank ct₂.args (r := .dt d.slot) _ a₂))
    exact pairwise_ne (fun hab ys xs h => hab xs ys h.symm)
      (List.pairwise_map.mp (DtsOk.mem hrk d hdm).disjoint)
      hct₁ hct₂ (fun h => hne (by rw [h])) _ _ heq'
  · intro d hd cc hcc hc
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcc
    obtain ⟨hf, hsels⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨hG, hv⟩ := funSym_eq c hF hi hfuns hok hf hc
    dsimp only; rw [hv]; clear hv
    revert hG; generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G; rintro rfl
    intro _ j selSym hss hsel
    obtain ⟨hj, hfs⟩ := selsOk_get hsels hss
    obtain ⟨hGs, hvs⟩ := funSym_eq c hF hi hfuns hok hfs hsel
    rw [hvs]; clear hvs
    revert hGs; generalize (dagToSig (F.dag g.dts)).funs.get ⟨selSym, hsel⟩ = Gs; rintro rfl
    intro _ hcod args
    have e : FunVal.apply (FnSig.up (R := Rat) ct.args (.dt d.slot)
        (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩)) args =
          (ctorView c rank d.slot ct).app (tupOf rank ct.args args) :=
      apply_up_tupOf rank ct.args _ _
    have key : c.funVal selSym ⟨[.dt d.slot], ct.args[j.val]'hj⟩
        ((ctorView c rank d.slot ct).app (tupOf rank ct.args args)) =
          tupGet rank ct.args (tupOf rank ct.args args) j hj := by
      rw [← selsView_get c rank d.slot ct.args ct.sels _ j hj selSym hss]
      exact congrArg (fun t => tupGet rank ct.args t j hj)
        ((DtsOk.mem hrk d hdm).selector _ (List.mem_map_of_mem hct) _)
    show castSortVal hcod ((ct.args[j.val]'hj).up (c.funVal selSym ⟨[.dt d.slot], ct.args[j.val]'hj⟩
      (FunVal.apply (FnSig.up (R := Rat) ct.args (.dt d.slot)
        (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩)) args))) = argsValGet args j
    rw [e]
    show castSortVal hcod ((ct.args[j.val]'hj).up (c.funVal selSym ⟨[.dt d.slot], ct.args[j.val]'hj⟩
      ((ctorView c rank d.slot ct).app (tupOf rank ct.args args)))) = argsValGet args j
    rw [key]
    exact cast_of_sigma (argsValGet_tupOf rank ct.args args j.val j.isLt) hcod
  · rintro ⟨k, x⟩ ⟨p, y⟩ ⟨d, hd, hdid, cc, hcc, hc, hret, args, j, harg, hpar, hsub⟩
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcc
    change d.slot = p at hdid; subst hdid
    obtain ⟨hf, _⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨hG, hv⟩ := funSym_eq c hF hi hfuns hok hf hc
    revert hret args j harg hpar hsub; dsimp only; rw [hv]; clear hv
    revert hG; generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G
    rintro rfl args j harg hsub _ hpar
    have hpar' : (ctorView c rank d.slot ct).app (tupOf rank ct.args args) = y :=
      (apply_up_tupOf rank ct.args (r := .dt d.slot) _ args).symm.trans hpar
    subst hpar'
    show rank k x < rank d.slot ((ctorView c rank d.slot ct).app (tupOf rank ct.args args))
    rw [rank_of_sigma rank ((sigma_of_cast harg hsub).trans
      (argsValGet_tupOf rank ct.args args j.val j.isLt))]
    exact ranksLt_get rank ct.args _ _
      ((DtsOk.mem hrk d hdm).rank _ (List.mem_map_of_mem hct) _) j.val _

#assert_std3 Goal.DtOk.encDtOk
#assert_std3 Goal.dtOk_of_nil

end LeanQbe.T.Examples.Sundance.Tactic
