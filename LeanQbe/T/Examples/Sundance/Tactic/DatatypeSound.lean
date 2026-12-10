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

@[expose] public section

/-! ## Argument tuples -/

section Tup

variable {U : Nat → Type} (rank : (j : Nat) → U j → Nat)

/-- The goal tuple of an SMT argument tuple. -/
def tupOf : (ss : List Srt) → ArgsVal Rat U U (ss.map Srt.toSmt) →
    HTup ((fieldsOf rank ss).map Sigma.fst)
  | [], _ => PUnit.unit
  | s :: ss, .cons x xs => (s.down x, tupOf ss xs)

/-- The SMT argument tuple of a goal tuple. -/
def argsOf : (ss : List Srt) → HTup ((fieldsOf rank ss).map Sigma.fst) →
    ArgsVal Rat U U (ss.map Srt.toSmt)
  | [], _ => .nil
  | s :: ss, (x, xs) => .cons (s.up x) (argsOf ss xs)

/-- Component `i` of a goal tuple. -/
def tupGet : (ss : List Srt) → HTup ((fieldsOf rank ss).map Sigma.fst) → (i : Nat) →
    (h : i < ss.length) → (ss[i]'h).carrier U
  | _ :: _, (x, _), 0, _ => x
  | _ :: ss, (_, xs), i + 1, h => tupGet ss xs i (Nat.lt_of_succ_lt_succ h)

theorem Srt.up_down {R : Type} (s : Srt) (x : Value R U U s.toSmt) :
    Srt.up (U := U) s (Srt.down s x) = x := by
  cases s <;> rfl

theorem tupOf_argsOf : ∀ (ss : List Srt) (t : HTup ((fieldsOf rank ss).map Sigma.fst)),
    tupOf rank ss (argsOf rank ss t) = t
  | [], _ => rfl
  | s :: ss, (x, xs) => by
    show (s.down (s.up x), tupOf rank ss (argsOf rank ss xs)) = (x, xs)
    rw [Srt.down_up, tupOf_argsOf ss xs]
    rfl

theorem argsOf_tupOf : ∀ (ss : List Srt) (a : ArgsVal Rat U U (ss.map Srt.toSmt)),
    argsOf rank ss (tupOf rank ss a) = a
  | [], .nil => rfl
  | s :: ss, .cons x xs => by
    show ArgsVal.cons (s.up (s.down x)) (argsOf rank ss (tupOf rank ss xs)) = .cons x xs
    rw [Srt.up_down, argsOf_tupOf ss xs]

theorem tupOf_inj {ss : List Srt} {a b : ArgsVal Rat U U (ss.map Srt.toSmt)}
    (h : tupOf rank ss a = tupOf rank ss b) : a = b := by
  rw [← argsOf_tupOf rank ss a, h, argsOf_tupOf]

theorem apply_up_tupOf : ∀ (ss : List Srt) {r : Srt} (v : FnSig.funCarrier U ss r)
    (xs : ArgsVal Rat U U (ss.map Srt.toSmt)),
    FunVal.apply (FnSig.up (R := Rat) ss r v) xs =
      r.up (Curry.app _ (toCurry rank ss r v) (tupOf rank ss xs))
  | [], _, _, .nil => rfl
  | s :: ss, _, f, .cons x xs => apply_up_tupOf ss (f (s.down x)) xs

theorem argsValGet_tupOf : ∀ (ss : List Srt) (xs : ArgsVal Rat U U (ss.map Srt.toSmt)) (i : Nat)
    (h : i < (ss.map Srt.toSmt).length),
    (⟨_, argsValGet xs ⟨i, h⟩⟩ : Σ σ, Value Rat U U σ) =
      ⟨(ss[i]'(by simpa using h)).toSmt,
        (ss[i]'(by simpa using h)).up (tupGet rank ss (tupOf rank ss xs) i (by simpa using h))⟩
  | s :: ss, .cons x xs, 0, _ => by
    show (⟨s.toSmt, x⟩ : Σ σ, Value Rat U U σ) = ⟨s.toSmt, s.up (s.down x)⟩
    rw [Srt.up_down]
  | _ :: ss, .cons _ xs, i + 1, h => argsValGet_tupOf ss xs i (Nat.lt_of_succ_lt_succ h)

theorem ranksLt_get : ∀ (ss : List Srt) (t : HTup ((fieldsOf rank ss).map Sigma.fst)) (n : Nat),
    RanksLt (fieldsOf rank ss) t n →
      ∀ i (h : i < ss.length), (ss[i]'h).rankOf rank (tupGet rank ss t i h) < n
  | _ :: _, (_, _), _, ⟨h1, _⟩, 0, _ => h1
  | _ :: ss, (_, xs), n, ⟨_, h2⟩, i + 1, _ => ranksLt_get ss xs n h2 i _

theorem rank_of_sigma {s : Srt} {t : s.carrier U} {k : Nat} {x : U k}
    (h : (⟨.dt k, x⟩ : Σ σ, Value Rat U U σ) = ⟨s.toSmt, s.up t⟩) :
    rank k x = s.rankOf rank t := by
  cases s with
  | dt k' =>
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    cases h1
    cases eq_of_heq h2
    rfl
  | _ => cases (Sigma.mk.inj h).1

end Tup

theorem selsView_get (c : Ctx) (rank : (j : Nat) → c.sorts.U j → Nat) (j : Nat) :
    ∀ (ss : List Srt) (sels : List Nat) (y : c.sorts.U j) (i : Nat) (h : i < ss.length)
      (sel : Nat), sels[i]? = some sel →
      tupGet rank ss (Sels.app _ (selsView c rank j ss sels) y) i h =
        c.funVal sel ⟨[.dt j], ss[i]'h⟩ y
  | _ :: _, _ :: _, _, 0, _, _, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    rfl
  | _ :: ss, _ :: fs, y, i + 1, h, sel, hs =>
    selsView_get c rank j ss fs y i (Nat.lt_of_succ_lt_succ h) sel (by simpa using hs)
  | _ :: _, [], _, _, _, _, hs => by simp at hs

theorem cast_of_sigma {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort} {v : M.Val σ₁}
    {w : M.Val σ₂} (hs : (⟨σ₁, v⟩ : Σ σ, M.Val σ) = ⟨σ₂, w⟩) (h : σ₂ = σ₁) :
    castSortVal h w = v := by
  subst h
  cases hs
  rfl

theorem sigma_of_cast {sig : Sig} {M : Model sig} {σ₁ σ₂ : SmtSort} {v : M.Val σ₁}
    {w : M.Val σ₂} (h : σ₁ = σ₂) (hc : castSortVal h v = w) :
    (⟨σ₂, w⟩ : Σ σ, M.Val σ) = ⟨σ₁, v⟩ := by
  subst h hc
  rfl

/-! ## Goal side conditions -/

/-- Goals without datatypes satisfy `DtOk`. -/
theorem Goal.dtOk_of_nil {g : Goal} (c : Ctx) (h : g.dts = []) : g.DtOk c :=
  ⟨fun _ _ => 0, by rw [h]; trivial⟩

theorem DtsOk.mem {c : Ctx} {rank : (j : Nat) → c.sorts.U j → Nat} :
    ∀ {ds : List DtSpec}, DtsOk c rank ds → ∀ d ∈ ds, d.Ok c rank
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, hs⟩, d, .tail _ hd => DtsOk.mem hs d hd

theorem dtsOk_ctor {g : Goal} (h : g.dtsOk = true) {d : DtSpec} (hd : d ∈ g.dts) {ct : CtorSpec}
    (hct : ct ∈ d.ctors) :
    g.funs[ct.fn]? = some ⟨ct.args, .dt d.slot⟩ ∧ selsOk g.funs d.slot ct.args ct.sels = true := by
  simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at h
  have := (h.1.1.1.2 d hd).2 ct hct
  simpa only [CtorSpec.ok, Bool.and_eq_true, decide_eq_true_eq] using this

theorem selsOk_get {funs : List FnSig} {j : Nat} :
    ∀ {as : List Srt} {ss : List Nat}, selsOk funs j as ss = true →
      ∀ {i : Nat} {s : Nat}, ss[i]? = some s →
        ∃ h : i < as.length, funs[s]? = some ⟨[.dt j], as[i]'h⟩
  | _ :: _, _ :: _, h, 0, s, hs => by
    simp only [selsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
    subst hs
    exact ⟨by simp, h.1⟩
  | _ :: _, _ :: _, h, i + 1, s, hs => by
    simp only [selsOk, Bool.and_eq_true] at h
    obtain ⟨hi, he⟩ := selsOk_get h.2 (i := i) (by simpa using hs)
    exact ⟨by simpa using hi, he⟩
  | [], [], _, _, _, hs => by simp at hs
  | [], _ :: _, h, _, _, _ => by simp [selsOk] at h
  | _ :: _, [], h, _, _, _ => by simp [selsOk] at h

theorem pairwise_ne {α : Type} {R : α → α → Prop} (hR : ∀ {a b}, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b
  | x :: _, h, a, b, ha, hb, hab => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · rw [ha']; exact h.1 b hb'
    · rw [hb']; exact hR (h.1 a ha')
    · exact pairwise_ne hR h.2 ha' hb' hab

theorem Srt.toSmt_eq_dt {s : Srt} {k : Nat} (h : s.toSmt = .dt k) : s = .dt k := by
  cases s <;> simp_all [Srt.toSmt]

/-! ## The datatype axioms -/

section Model

variable {g : Goal} {c : Ctx} {F : EncState}

/-- The interpretation of symbol `f` with table entry `e`. -/
theorem sym_spec (hF : F.Small) (hi : F.Inv) {f : Nat} {e : SymEntry} (he : F.syms[f]? = some e)
    (hd : e.sig.dtOk g.ds = true) (hc : f < (dagToSig (F.dag g.dts)).funs.length) :
    ∃ hG : e.sig.toFunSig = (dagToSig (F.dag g.dts)).funs.get ⟨f, hc⟩,
      (encModel c F g.dts).sym ⟨f, hc⟩ =
        castFun hG (FnSig.up e.sig.args e.sig.ret (c.srcVal e.src e.sig)) :=
  let ⟨_, hG, hv⟩ := encModel_sym (c := c) hF hi he hd
  ⟨hG, hv⟩

/-- The datatype laws of `g` in `c` give the datatype axioms of `g.dts` in every encoder model. -/
theorem Goal.DtOk.encDtOk (h : g.DtOk c) : g.EncDtOk c := by
  intro F hF hi hfuns hok
  obtain ⟨rank, hrk⟩ := h
  have hfunsDt : ∀ sig ∈ g.funs, sig.dtOk g.ds = true := by
    simp only [Goal.dtsOk, Bool.and_eq_true, List.all_eq_true] at hok
    exact hok.1.1.1.1.2
  have funFacts : ∀ f sig, g.funs[f]? = some sig → ∀ hc : f < (dagToSig (F.dag g.dts)).funs.length,
      ∃ hG : sig.toFunSig = (dagToSig (F.dag g.dts)).funs.get ⟨f, hc⟩,
        (encModel c F g.dts).sym ⟨f, hc⟩ =
          castFun hG (FnSig.up sig.args sig.ret (c.funVal f sig)) :=
    fun f sig hf hc =>
      let ⟨_, he⟩ := hfuns f sig hf
      sym_spec hF hi he (hfunsDt sig (List.mem_of_getElem? hf)) hc
  refine ⟨?_, ?_, ?_, ?_, ⟨rank, ?_⟩⟩
  · intro d hd x
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    have hlaw := DtsOk.mem hrk d hdm
    obtain ⟨cv, hcv, xs, hxs⟩ := hlaw.exhaustive x
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcv
    refine ⟨⟨ct.fn, ct.sels⟩, List.mem_map.mpr ⟨ct, hct, rfl⟩, ?_⟩
    obtain ⟨hf, _⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨r, he⟩ := hfuns _ _ hf
    obtain ⟨hc, _⟩ := funs_get (dts := g.dts) hF hi he (hfunsDt _ (List.mem_of_getElem? hf))
    obtain ⟨hG, hv⟩ := funFacts _ _ hf hc
    unfold isCtorVal
    refine ⟨hc, ?_⟩
    simp only [Model.symApply, hv]
    clear hv
    revert hG
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G
    intro hG
    subst hG
    refine ⟨rfl, argsOf rank ct.args xs, ?_⟩
    show FunVal.apply (FnSig.up (R := Rat) ct.args (.dt d.slot)
      (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩)) (argsOf rank ct.args xs) = x
    have e : FunVal.apply (FnSig.up (R := Rat) ct.args (.dt d.slot)
        (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩)) (argsOf rank ct.args xs) =
          (ctorView c rank d.slot ct).app (tupOf rank ct.args (argsOf rank ct.args xs)) :=
      apply_up_tupOf rank ct.args _ _
    have ht : tupOf rank ct.args (argsOf rank ct.args xs) = xs := tupOf_argsOf rank ct.args xs
    rw [e, ht]
    exact hxs
  · intro d hd cc hcc hc
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcc
    have hlaw := DtsOk.mem hrk d hdm
    obtain ⟨hf, _⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨hG, hv⟩ := funFacts _ _ hf hc
    simp only [Model.symApply, hv]
    clear hv
    revert hG
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G
    intro hG
    subst hG
    intro _ a₁ a₂ heq
    have e1 :=
      apply_up_tupOf rank ct.args (r := .dt d.slot) (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩) a₁
    have e2 :=
      apply_up_tupOf rank ct.args (r := .dt d.slot) (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩) a₂
    have heq' : (ctorView c rank d.slot ct).app (tupOf rank ct.args a₁) =
        (ctorView c rank d.slot ct).app (tupOf rank ct.args a₂) :=
      e1.symm.trans (heq.trans e2)
    have hmem : ctorView c rank d.slot ct ∈ d.ctors.map (ctorView c rank d.slot) :=
      List.mem_map_of_mem hct
    have h1 := hlaw.selector _ hmem (tupOf rank ct.args a₁)
    have h2 := hlaw.selector _ hmem (tupOf rank ct.args a₂)
    rw [heq', h2] at h1
    exact tupOf_inj rank h1.symm
  · intro d hd c₁ hc₁m c₂ hc₂m hne hc₁ hr₁ a₁ hc₂ hr₂ a₂
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct₁, hct₁, rfl⟩ := List.mem_map.mp hc₁m
    obtain ⟨ct₂, hct₂, rfl⟩ := List.mem_map.mp hc₂m
    have hlaw := DtsOk.mem hrk d hdm
    obtain ⟨hf₁, _⟩ := dtsOk_ctor hok hdm hct₁
    obtain ⟨hf₂, _⟩ := dtsOk_ctor hok hdm hct₂
    obtain ⟨hG₁, hv₁⟩ := funFacts _ _ hf₁ hc₁
    obtain ⟨hG₂, hv₂⟩ := funFacts _ _ hf₂ hc₂
    revert hr₁ a₁ hr₂ a₂
    simp only [Model.symApply, hv₁, hv₂]
    clear hv₁ hv₂
    revert hG₁ hG₂
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct₁.fn, hc₁⟩ = G₁
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct₂.fn, hc₂⟩ = G₂
    intro hG₁ hG₂
    subst hG₁ hG₂
    intro a₁ _ a₂ _ heq
    have e1 :=
      apply_up_tupOf rank ct₁.args (r := .dt d.slot) (c.funVal ct₁.fn ⟨ct₁.args, .dt d.slot⟩) a₁
    have e2 :=
      apply_up_tupOf rank ct₂.args (r := .dt d.slot) (c.funVal ct₂.fn ⟨ct₂.args, .dt d.slot⟩) a₂
    have heq' : (ctorView c rank d.slot ct₁).app (tupOf rank ct₁.args a₁) =
        (ctorView c rank d.slot ct₂).app (tupOf rank ct₂.args a₂) :=
      e1.symm.trans (heq.trans e2)
    have hne' : ct₁ ≠ ct₂ := fun h => hne (by rw [h])
    have hpw := List.pairwise_map.mp hlaw.disjoint
    exact pairwise_ne (fun hab ys xs h => hab xs ys h.symm) hpw hct₁ hct₂ hne' _ _ heq'
  · intro d hd cc hcc hc
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcc
    have hlaw := DtsOk.mem hrk d hdm
    obtain ⟨hf, hsels⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨hG, hv⟩ := funFacts _ _ hf hc
    simp only [Model.symApply, hv]
    clear hv
    revert hG
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G
    intro hG
    subst hG
    intro hret j selSym hss hsel
    obtain ⟨hj, hfs⟩ := selsOk_get hsels hss
    obtain ⟨hGs, hvs⟩ := funFacts _ _ hfs hsel
    simp only [hvs]
    clear hvs
    revert hGs
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨selSym, hsel⟩ = Gs
    intro hGs
    subst hGs
    intro hdom hcod args
    have hmem : ctorView c rank d.slot ct ∈ d.ctors.map (ctorView c rank d.slot) :=
      List.mem_map_of_mem hct
    have hsel' := selsView_get c rank d.slot ct.args ct.sels
      ((ctorView c rank d.slot ct).app (tupOf rank ct.args args)) j hj selSym hss
    have hsl := hlaw.selector _ hmem (tupOf rank ct.args args)
    have key : c.funVal selSym ⟨[.dt d.slot], ct.args[j.val]'hj⟩
        ((ctorView c rank d.slot ct).app (tupOf rank ct.args args)) =
          tupGet rank ct.args (tupOf rank ct.args args) j hj := by
      rw [← hsel']
      exact congrArg (fun t => tupGet rank ct.args t j hj) hsl
    show castSortVal hcod ((ct.args[j.val]'hj).up (c.funVal selSym ⟨[.dt d.slot], ct.args[j.val]'hj⟩
      (FunVal.apply (FnSig.up (R := Rat) ct.args (.dt d.slot)
        (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩)) args))) = argsValGet args j
    have e : FunVal.apply (FnSig.up (R := Rat) ct.args (.dt d.slot)
        (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩)) args =
          (ctorView c rank d.slot ct).app (tupOf rank ct.args args) :=
      apply_up_tupOf rank ct.args _ _
    rw [e]
    show castSortVal hcod ((ct.args[j.val]'hj).up (c.funVal selSym ⟨[.dt d.slot], ct.args[j.val]'hj⟩
      ((ctorView c rank d.slot ct).app (tupOf rank ct.args args)))) = argsValGet args j
    rw [key]
    exact cast_of_sigma (argsValGet_tupOf rank ct.args args j.val j.isLt) hcod
  · rintro ⟨k, x⟩ ⟨p, y⟩ ⟨d, hd, hdid, cc, hcc, hc, hret, args, j, harg, hpar, hsub⟩
    obtain ⟨d, hdm, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ct, hct, rfl⟩ := List.mem_map.mp hcc
    change d.slot = p at hdid
    subst hdid
    have hlaw := DtsOk.mem hrk d hdm
    obtain ⟨hf, _⟩ := dtsOk_ctor hok hdm hct
    obtain ⟨hG, hv⟩ := funFacts _ _ hf hc
    revert hret args j harg hpar hsub
    simp only [Model.symApply, hv]
    clear hv
    revert hG
    generalize (dagToSig (F.dag g.dts)).funs.get ⟨ct.fn, hc⟩ = G
    intro hG
    subst hG
    intro args j harg hsub hret hpar
    have hpar' : (ctorView c rank d.slot ct).app (tupOf rank ct.args args) = y :=
      (apply_up_tupOf rank ct.args (r := .dt d.slot)
        (c.funVal ct.fn ⟨ct.args, .dt d.slot⟩) args).symm.trans hpar
    subst hpar'
    have hmem : ctorView c rank d.slot ct ∈ d.ctors.map (ctorView c rank d.slot) :=
      List.mem_map_of_mem hct
    have hs := argsValGet_tupOf rank ct.args args j.val j.isLt
    have hx := sigma_of_cast harg hsub
    have hr := rank_of_sigma rank (hx.trans hs)
    show rank k x < rank d.slot ((ctorView c rank d.slot ct).app (tupOf rank ct.args args))
    rw [hr]
    exact ranksLt_get rank ct.args _ _ (hlaw.rank _ hmem (tupOf rank ct.args args)) j.val _

end Model

end

#assert_std3 Goal.DtOk.encDtOk
#assert_std3 Goal.dtOk_of_nil

end LeanQbe.T.Examples.Sundance.Tactic
