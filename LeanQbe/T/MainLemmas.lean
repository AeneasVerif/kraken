module

public import LeanQbe.T.Main
import LeanQbe.T.OptLemmas
import LeanQbe.T.LegalLemmas
import LeanQbe.T.RegaLemmas
import LeanQbe.T.RegaStackLemmas
import LeanQbe.T.TargetLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Soundness of `LeanQbe.T.Main` & `Compiled` Harness

* **Signature & contract transfer**: `fnSpec_of_spec`, `encodeTup_eq_cast_of_legalSig_eq`,
  `legal_xpost_of_legalSig_eq`, `legal_xpost_i64`, and `fnSpec_of_legalEnv_legalSig_eq`
  (`noExit` and general `legalXPost` variants).
* **Cross-function label uniqueness**: `lname_inj_cross`, `lname_ne_cross`, `stringsNodup_nodup`,
  `append_label_mem`, `append_label_unique`, and `compileModule*_labelsUnique`.
* **End-to-end compilation soundness**: `compileFn*_correct` and `compile*_sound` over acyclic
  modules checked by `Module.checkAcyclic` (`0`-table, `OptConfig`, and `CallTable` variants).
* **Kernel-certificate harness**: `TargetLayout`, `Compiled`, `checkCompile`, `compileChecked`,
  and `TargetInit` (`run_fnSpec*`, `run_ret1*`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

open Std Std.ExtHashMap

instance (priority := low) postPairOk_id (T : Target) : PostPairOkAux T false where
  label_mem h ds _ hm := by
    dsimp [Isa.hasPostPair, Isa.postPair] at h ⊢
    cases hp : T.toIsa.postPair? with | none => exact hm | some _ => rw [hp] at h; cases h
  lowerFn_correct h host hints E f Γ n nX bound {_ _} hwf hl hc hu hfr hn hcal hex := by
    dsimp [Isa.hasPostPair, Isa.postPair] at h hc
    cases hp : T.toIsa.postPair? with
    | none =>
      rw [hp] at hc
      exact Rega.lowerFn_correct T host hints E f Γ n nX bound hwf hl hc hu hfr hn hcal hex
    | some _ => rw [hp] at h; cases h

instance (priority := low) postPairOkTables_id (T : Target) : PostPairOkTablesAux T false where
  label_mem h ds _ hm := by
    dsimp [Isa.hasPostPair, Isa.postPair] at h ⊢
    cases hp : T.toIsa.postPair? with | none => exact hm | some _ => rw [hp] at h; cases h
  lowerFn_tables_correct h host hints E tables f Γ n nX bound {_ _} hwf hl hc hu hfr hn hcal hex
      htables := by
    dsimp [Isa.hasPostPair, Isa.postPair] at h hc
    cases hp : T.toIsa.postPair? with
    | none =>
      rw [hp] at hc
      exact Rega.lowerFn_tables_correct T host hints E tables f Γ n nX bound hwf hl hc hu hfr hn
        hcal hex htables
    | some _ => rw [hp] at h; cases h

private theorem lowerFn_tables_head_eq {I : Isa} {h : I.Hints} {E : Rega.Ext}
    {tables : List CallTable} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f tables = .ok c) : c.head? = some (I.frame.label f.name) := by
  unfold Rega.lowerFn at hl; split at hl; · cases hl
  · cases hal : I.assignArgs f.as with
    | none => simp [hal] at hl
    | some argLocs =>
      cases hrl : I.assignRets f.rs with
      | none => simp [hal, hrl] at hl
      | some _ =>
        simp only [hal, hrl] at hl
        cases hb : Rega.bindAbiParams I argLocs 0
            { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } with
        | none => simp [hb] at hl
        | some _ =>
          simp only [hb] at hl; split at hl
          · simp only [Except.ok.injEq] at hl; subst hl; rfl
          · cases hl

theorem lowerFn_tables_postPair_label_mem {I : Isa} (hcl : Rega.LabelClean I)
    {h : I.Hints} {E : Rega.Ext} {tables : List CallTable} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f tables = .ok c) :
    ∀ (i : Nat) (l : Sym), (I.postPair c)[i]? = some (I.frame.label l) →
      l = f.name ∨ ∃ a, l = Rega.lname f.name a := fun _ l hi => by
  rcases hcl.postPair_label_mem c f.name l (lowerFn_tables_head_eq hl)
      (List.mem_of_getElem? hi) with hmem | hsyn
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem; exact Rega.lowerFn_label_mem hcl hl hj
  · exact Or.inr hsyn

theorem lowerFn_tables_postPair_labelsUnique {I : Isa} (hcl : Rega.LabelClean I)
    {h : I.Hints} {E : Rega.Ext} {tables : List CallTable} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f tables = .ok c) :
    ∀ (i j : Nat) (l : Sym), (I.postPair c)[i]? = some (I.frame.label l) →
      (I.postPair c)[j]? = some (I.frame.label l) → i = j :=
  hcl.postPair_labelsUnique c (Rega.lowerFn_labelsUnique hcl hl)

theorem lowerFn_postPair_label_mem {I : Isa} (hcl : Rega.LabelClean I)
    {h : I.Hints} {E : Rega.Ext} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f = .ok c) :
    ∀ (i : Nat) (l : Sym), (I.postPair c)[i]? = some (I.frame.label l) →
      l = f.name ∨ ∃ a, l = Rega.lname f.name a :=
  lowerFn_tables_postPair_label_mem (tables := []) hcl hl

theorem lowerFn_postPair_labelsUnique {I : Isa} (hcl : Rega.LabelClean I)
    {h : I.Hints} {E : Rega.Ext} {f : Fn} {c : List I.Directive}
    (hl : Rega.lowerFn I h E f = .ok c) :
    ∀ (i j : Nat) (l : Sym), (I.postPair c)[i]? = some (I.frame.label l) →
      (I.postPair c)[j]? = some (I.frame.label l) → i = j :=
  lowerFn_tables_postPair_labelsUnique (tables := []) hcl hl

/-! ## `Target.FnSpec` variance and cast helpers -/

private theorem fnSpec_of_spec {T : Target} {h : T.mach.Host} {sym : Sym} {as bs : List Ty}
    {spec₁ spec₂ : Spec as bs} {n nX : Nat}
    (him : ∀ args m Q X, spec₂ args m Q X → spec₁ args m Q X)
    (hf : T.FnSpec h sym spec₁ n nX) : T.FnSpec h sym spec₂ n nX :=
  fun args m Q X hs => hf args m Q X (him args m Q X hs)

theorem Target.argsIn_cast {T : Target} {as as' : List Ty} (h : as = as') (xs : Tup Val as)
    (s : T.mach.MData) : T.ArgsIn (cast (congrArg (Tup Val) h) xs) s ↔ T.ArgsIn xs s := by
  subst h; rfl

theorem Target.retsIn_cast {T : Target} {bs bs' : List Ty} (h : bs = bs') (ys : Tup Val bs)
    (s : T.mach.MData) : T.RetsIn (cast (congrArg (Tup Val) h) ys) s ↔ T.RetsIn ys s := by
  subst h; rfl

/-! ## Identity-signature transfer across `legalEnv` -/

theorem legalTys_length_ge_one (lt : LegalTarget) : ∀ t : Ty, 1 ≤ (lt.legalTys t).length
  | .bool | .bits _ | .float _ => Nat.le_refl 1
  | .pair a b => by
    unfold LegalTarget.legalTys; split
    · exact Nat.le_refl 1
    · rw [List.length_append]
      have ha := legalTys_length_ge_one lt a; have hb := legalTys_length_ge_one lt b; omega

theorem legalSig_length_ge (lt : LegalTarget) : ∀ ts : List Ty, ts.length ≤ (lt.legalSig ts).length
  | [] => Nat.le_refl 0
  | t :: ts => by
    simp only [LegalTarget.legalSig, List.length_append, List.length_cons]
    have ht := legalTys_length_ge_one lt t; have hts := legalSig_length_ge lt ts; omega

theorem legalSig_eq_cons_iff {lt : LegalTarget} {t : Ty} {ts : List Ty}
    (h : lt.legalSig (t :: ts) = t :: ts) : lt.legalTys t = [t] ∧ lt.legalSig ts = ts := by
  have hlen := congrArg List.length h
  simp only [LegalTarget.legalSig, List.length_append, List.length_cons] at hlen
  have h1 := legalTys_length_ge_one lt t; have h2 := legalSig_length_ge lt ts
  exact List.append_inj (show lt.legalTys t ++ lt.legalSig ts = [t] ++ ts from h)
    (by simp; omega)

private theorem encodeVal_heq_of_legalTys_eq (lt : LegalTarget) :
    ∀ {t : Ty}, lt.legalTys t = [t] → (v : Val t) →
      HEq (encodeVal lt t v) (show Tup Val [t] from (v, ()))
  | .bool, _, _ | .float _, _, _ => HEq.rfl
  | .bits _, h, v => by
    simp only [LegalTarget.legalTys, List.cons.injEq, Ty.bits.injEq, and_true] at h
    dsimp only [encodeVal]; rw [setWidth_eq_cast h.symm v]; exact cast_heq _ _
  | .pair a b, h, p => by
    by_cases hp : lt.keepsPacked (.pair a b) = true
    · rw [encodeVal_pair_packed lt hp p]; exact cast_heq _ _
    · exfalso
      have hlen := congrArg List.length h
      simp only [LegalTarget.legalTys, Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_singleton] at hlen
      have ha := legalTys_length_ge_one lt a; have hb := legalTys_length_ge_one lt b; omega

private theorem tupAppend_heq {α : Type} {f : α → Type} {a a' b b' : List α}
    (ha : a = a') (hb : b = b') {x : Tup f a} {x' : Tup f a'} {y : Tup f b} {y' : Tup f b'}
    (hx : HEq x x') (hy : HEq y y') : HEq (tupAppend x y) (tupAppend x' y') := by
  subst ha; subst hb; cases eq_of_heq hx; cases eq_of_heq hy; exact HEq.rfl

theorem encodeTup_heq_of_legalSig_eq (lt : LegalTarget) :
    ∀ {ts : List Ty}, lt.legalSig ts = ts → (xs : Tup Val ts) → HEq (encodeTup lt ts xs) xs
  | [], _, () => HEq.rfl
  | _ :: _, h, (x, xs) => by
    obtain ⟨ht, hts⟩ := legalSig_eq_cons_iff h; dsimp only [encodeTup]
    exact tupAppend_heq ht hts (encodeVal_heq_of_legalTys_eq lt ht x)
      (encodeTup_heq_of_legalSig_eq lt hts xs)

theorem encodeTup_eq_cast_of_legalSig_eq {lt : LegalTarget} {ts : List Ty}
    (h : lt.legalSig ts = ts) (xs : Tup Val ts) :
    encodeTup lt ts xs = cast (congrArg (Tup Val) h.symm) xs :=
  eq_of_heq ((encodeTup_heq_of_legalSig_eq lt h xs).trans (cast_heq _ _).symm)

theorem legal_xpost_aux (X : XPost) (g : Sym) (m : Mem 64) {cs ts : List Ty}
    {xs : Tup Val ts} {ys : Tup Val cs} (h1 : ts = cs) (h2 : HEq xs ys)
    (hx : X g cs ys m) : X g ts xs m := by
  subst h1; cases eq_of_heq h2; exact hx

theorem legal_xpost_of_legalSig_eq {lt : LegalTarget} {cs : List Ty}
    (h : lt.legalSig cs = cs) {X : XPost} {g : Sym} {xs : Tup Val cs} {m : Mem 64}
    (hx : X g cs xs m) : X g (lt.legalSig cs) (encodeTup lt cs xs) m :=
  legal_xpost_aux X g m h (encodeTup_heq_of_legalSig_eq lt h xs) hx

theorem legal_xpost_i64 {lt : LegalTarget} (h : lt.legalSig [i64] = [i64])
    {X : XPost} {g : Sym} {v : BitVec 64} {m : Mem 64}
    (hx : X g [i64] (v, ()) m) :
    X g (lt.legalSig [i64]) (encodeTup lt [i64] (v, ())) m :=
  legal_xpost_of_legalSig_eq h hx

private theorem legalXPost_cast {lt : LegalTarget} {X : XPost} {g : Sym}
    {cs cs' : List Ty} (hcs : lt.legalSig cs = cs') {xs : Tup Val cs}
    {ys : Tup Val cs'} {m : Mem 64}
    (hy : cast (congrArg (Tup Val) hcs) (encodeTup lt cs xs) = ys)
    (hx : X g (lt.legalSig cs) (encodeTup lt cs xs) m) : X g cs' ys m := by
  subst hcs; subst hy; exact hx

theorem fnSpec_of_legalEnv_legalSig_eq {T : Target} {host : T.mach.Host} {lt : LegalTarget}
    {M : Module} {Γ : Env} {sym : Sym} {as bs : List Ty} {n nX : Nat}
    (has : lt.legalSig as = as) (hbs : lt.legalSig bs = bs)
    (hmem : (sym, as, bs) ∈ M.sigs)
    (hf : T.FnSpec host sym
      (legalEnv lt (Env.ofModule M Γ) sym (lt.legalSig as) (lt.legalSig bs)) n nX) :
    T.FnSpec host sym
      (fun args m Q X => Γ sym as bs args m Q
        (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m')) n nX := by
  intro args m Q X hΓ s ra R hargs hra hspE hmemS
  let args' : Tup Val (lt.legalSig as) := cast (congrArg (Tup Val) has.symm) args
  let Q' : Post (lt.legalSig bs) := fun ys m' => Q (cast (congrArg (Tup Val) hbs) ys) m'
  have hleg : legalEnv lt (Env.ofModule M Γ) sym (lt.legalSig as) (lt.legalSig bs)
      args' m Q' X := by
    refine ⟨as, bs, rfl, rfl, args, Q,
      (fun g cs xs m' => X g (lt.legalSig cs) (encodeTup lt cs xs) m'),
      ?_, ?_, ?_, ⟨hmem, hΓ⟩⟩
    · rw [cast_eq]; exact encodeTup_eq_cast_of_legalSig_eq has args
    · rintro r m₁ ⟨xs, rfl, hq⟩
      dsimp only [Q']; rw [cast_eq, encodeTup_eq_cast_of_legalSig_eq hbs xs, cast_cast_eq]; exact hq
    · rintro g cs' ys m₁ ⟨cs, hcs, xs, hy, hx⟩; exact legalXPost_cast hcs hy hx
  have hargs' : T.ArgsIn args' s := (T.argsIn_cast has.symm args s).mpr hargs
  refine eventually_weaken _ _ _ _ ?_ (hf args' m Q' X hleg s ra R hargs' hra hspE hmemS)
  rintro st (⟨hpc, rets', m', hQ', hrets', hrest, hm'⟩ | hEx)
  · exact Or.inl ⟨hpc, cast (congrArg (Tup Val) hbs) rets', m', hQ',
      (T.retsIn_cast hbs rets' (T.mach.data st)).mpr hrets', hrest, hm'⟩
  · exact Or.inr hEx

theorem fnSpec_of_legalEnv_legalSig_eq_noExit {T : Target} {host : T.mach.Host}
    {lt : LegalTarget} {M : Module} {Γ : Env} {sym : Sym} {as bs : List Ty} {n nX : Nat}
    (has : lt.legalSig as = as) (hbs : lt.legalSig bs = bs)
    (hmem : (sym, as, bs) ∈ M.sigs)
    (hnoex : ∀ args m Q X X', Γ sym as bs args m Q X → Γ sym as bs args m Q X')
    (hf : T.FnSpec host sym
      (legalEnv lt (Env.ofModule M Γ) sym (lt.legalSig as) (lt.legalSig bs)) n nX) :
    T.FnSpec host sym (Γ sym as bs) n nX :=
  fnSpec_of_spec (fun args m Q X h => hnoex args m Q X _ h)
    (fnSpec_of_legalEnv_legalSig_eq has hbs hmem hf)

/-! ## Cross-function label uniqueness and fast `Nodup` lemmas -/

private theorem hasDotLChars_cons_ne {x y : Char} {zs : List Char}
    (h : ¬(x = '.' ∧ y = 'L')) :
    hasDotLChars (x :: y :: zs) = hasDotLChars (y :: zs) := by
  by_cases hx : x = '.' <;> by_cases hy : y = 'L'
  · exact absurd ⟨hx, hy⟩ h
  · subst hx; simp [hasDotLChars, hy]
  · simp [hasDotLChars, hx]
  · simp [hasDotLChars, hx]

theorem hasDotLChars_append_dotL : ∀ (xs ds : List Char),
    hasDotLChars (xs ++ '.' :: 'L' :: ds) = true
  | [], _ => rfl
  | x :: [], _ => by
    rw [List.cons_append, List.nil_append, hasDotLChars_cons_ne (fun h => by cases h.2)]; rfl
  | x :: y :: zs, ds => by
    by_cases h : x = '.' ∧ y = 'L'
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rw [List.cons_append, List.cons_append, hasDotLChars_cons_ne h]
      exact hasDotLChars_append_dotL (y :: zs) ds

private theorem natDigits_no_dot : ∀ fuel n acc, (∀ c ∈ acc, c ≠ '.') →
    ∀ c ∈ Rega.natDigits fuel n acc, c ≠ '.'
  | 0, _, _, hacc, c, hc => hacc c hc
  | fuel + 1, n, acc, hacc, c, hc => by
    have hd : ∀ d < 10, Char.ofNat (48 + d) ≠ '.' := by decide
    have hacc' : ∀ x ∈ Char.ofNat (48 + n % 10) :: acc, x ≠ '.' := fun x hx =>
      (List.mem_cons.mp hx).elim (fun e => e ▸ hd _ (Nat.mod_lt _ (by decide))) (hacc x)
    simp only [Rega.natDigits] at hc
    split at hc
    · exact natDigits_no_dot fuel (n / 10) _ hacc' c hc
    · exact hacc' c hc

private theorem dot_suffix_eq : ∀ (d₁ d₂ : List Char) {r₁ r₂ : List Char},
    (∀ c ∈ d₁, c ≠ '.') → (∀ c ∈ d₂, c ≠ '.') →
    d₁ ++ '.' :: r₁ = d₂ ++ '.' :: r₂ → r₁ = r₂
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: _, _, _, _, h2, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1.symm (h2 c List.mem_cons_self)
  | c :: _, [], _, _, h1, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd h.1 (h1 c List.mem_cons_self)
  | _ :: d₁, _ :: d₂, _, _, h1, h2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    exact dot_suffix_eq d₁ d₂ (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
      (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) h.2

private theorem lname_toList (fn : Sym) (a : Nat) :
    (Rega.lname fn a).toList =
      '.' :: 'L' :: (fn.toList ++ '.' :: Rega.natDigits (a + 1) a []) := by
  simp only [Rega.lname, String.toList_append, String.toList_ofList, List.append_assoc]; rfl

theorem lname_ne_cross {f g : Sym} {a : Nat} (hg : fnNameOk g = true) :
    Rega.lname f a ≠ g := fun h => by
  have h1 := congrArg (fun s => hasDotLChars s.toList) h
  rw [lname_toList] at h1
  simp only [hasDotLChars, fnNameOk, Bool.not_eq_true'] at h1 hg; rw [hg] at h1; cases h1

theorem lname_inj_cross {f g : Sym} {a b : Nat}
    (_hf : fnNameOk f = true) (_hg : fnNameOk g = true)
    (h : Rega.lname f a = Rega.lname g b) : f = g ∧ a = b := by
  have hl := congrArg String.toList h
  rw [lname_toList, lname_toList] at hl; simp only [List.cons.injEq, true_and] at hl
  have hrev := congrArg List.reverse hl
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append] at hrev
  have hd1 : ∀ c ∈ (Rega.natDigits (a + 1) a []).reverse, c ≠ '.' := fun c hc =>
    natDigits_no_dot (a + 1) a [] (fun _ h => by cases h) c (List.mem_reverse.mp hc)
  have hd2 : ∀ c ∈ (Rega.natDigits (b + 1) b []).reverse, c ≠ '.' := fun c hc =>
    natDigits_no_dot (b + 1) b [] (fun _ h => by cases h) c (List.mem_reverse.mp hc)
  have hfgRev : f.toList.reverse = g.toList.reverse := dot_suffix_eq _ _ hd1 hd2 hrev
  have hfg : f.toList = g.toList := by simpa using congrArg List.reverse hfgRev
  have heq : f = g := String.ext hfg
  subst heq; exact ⟨rfl, Rega.lname_inj h⟩

theorem stringsNodup_nodup {ss : List String} (h : stringsNodup ss = true) : ss.Nodup :=
  List.Pairwise.of_map (fun (s : String) => s.toList.reverse) (fun _ _ hne e => hne (e ▸ rfl))
    (listNodup_nodup h)

theorem labelsNodupBy_nodup {D : Type} (labelOf? : D → Option Sym) {prog : List D}
    (h : labelsNodupBy labelOf? prog = true) : (prog.filterMap labelOf?).Nodup :=
  stringsNodup_nodup h

theorem nodup_getElem?_inj {α : Type _} : ∀ {xs : List α} {i j : Nat} {x : α},
    xs.Nodup → xs[i]? = some x → xs[j]? = some x → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, 0, 0, _, _, _, _ => rfl
  | _ :: _, 0, _ + 1, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    exact absurd (hi ▸ List.mem_of_getElem? hj) hnd.1
  | _ :: _, _ + 1, 0, _, hnd, hi, hj => by
    simp only [List.nodup_cons] at hnd; simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    exact absurd (hj ▸ List.mem_of_getElem? hi) hnd.1
  | _ :: _, _ + 1, _ + 1, _, hnd, hi, hj =>
    congrArg Nat.succ (nodup_getElem?_inj (List.nodup_cons.mp hnd).2 hi hj)

theorem append_label_mem {D : Type _} (lbl : Sym → D) {a b : List D} {Pa Pb : Sym → Prop}
    (ha : ∀ (i : Nat) l, a[i]? = some (lbl l) → Pa l)
    (hb : ∀ (i : Nat) l, b[i]? = some (lbl l) → Pb l) :
    ∀ (i : Nat) l, (a ++ b)[i]? = some (lbl l) → Pa l ∨ Pb l := fun i l hi => by
  by_cases hlt : i < a.length
  · rw [List.getElem?_append_left hlt] at hi; exact Or.inl (ha i l hi)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi; exact Or.inr (hb _ l hi)

theorem append_label_unique {D : Type _} (lbl : Sym → D) {a b : List D}
    (hua : ∀ (i j : Nat) l, a[i]? = some (lbl l) → a[j]? = some (lbl l) → i = j)
    (hub : ∀ (i j : Nat) l, b[i]? = some (lbl l) → b[j]? = some (lbl l) → i = j)
    (hd : ∀ (i j : Nat) l, a[i]? = some (lbl l) → b[j]? = some (lbl l) → False) :
    ∀ (i j : Nat) l, (a ++ b)[i]? = some (lbl l) → (a ++ b)[j]? = some (lbl l) → i = j := by
  intro i j l hi hj
  by_cases hic : i < a.length <;> by_cases hjc : j < a.length
  · rw [List.getElem?_append_left hic] at hi; rw [List.getElem?_append_left hjc] at hj
    exact hua i j l hi hj
  · rw [List.getElem?_append_left hic] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
    exact (hd i (j - a.length) l hi hj).elim
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
    rw [List.getElem?_append_left hjc] at hj
    exact (hd j (i - a.length) l hj hi).elim
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hic)] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjc)] at hj
    have heq := hub (i - a.length) (j - a.length) l hi hj; omega

theorem exits_label_getElem? {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {exits : List Sym} {k : Nat} {l : Sym}
    (hk : (exits.map T.frame.label)[k]? = some (T.frame.label l)) : exits[k]? = some l := by
  rw [List.getElem?_map] at hk
  cases hx : exits[k]? with
  | none => simp [hx] at hk
  | some e => simp only [hx, Option.map_some, Option.some.injEq] at hk; rw [hcl.label_inj e l hk]

theorem compileListTables_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (midFn : T.toIsa.Hints → Fn → Fn) (hname : ∀ h f, (midFn h f).name = f.name) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {code : List T.Directive},
      compileList T.toIsa (compileFnWithMidTables T.toIsa midFn) fs hints = .ok code →
      (fs.map Fn.name).Nodup → fs.all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        code[j]? = some (T.frame.label l) → i = j)
  | [], [], _, hcm, _, _ => by
    dsimp only [compileList] at hcm; cases hcm; exact ⟨by simp, by simp⟩
  | [], _ :: _, _, hcm, _, _ | _ :: _, [], _, hcm, _, _ => by
    dsimp only [compileList] at hcm; cases hcm
  | f :: fs, h :: hs, code, hcm, hnd, hok => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.all_cons, Bool.and_eq_true] at hok
    dsimp only [compileList, compileFnWithMidTables] at hcm
    cases hlow : Rega.lowerFn T.toIsa h (midFn h f).ext (midFn h f) (midFn h f).tables with
    | error _ => simp [hlow] at hcm
    | ok c =>
      simp only [hlow] at hcm
      cases hrest : compileList T.toIsa (compileFnWithMidTables T.toIsa midFn) fs hs with
      | error _ => simp [hrest] at hcm
      | ok cs =>
        simp only [hrest, Except.ok.injEq] at hcm; subst hcm
        obtain ⟨ih_mem, ih_uniq⟩ := compileListTables_code_labels hcl midFn hname hrest hnd.2 hok.2
        have hc_mem : ∀ (i : Nat) (l : Sym), (T.toIsa.postPair c)[i]? = some (T.frame.label l) →
            l = f.name ∨ ∃ a, l = Rega.lname f.name a := fun i l hi => by
          simpa [hname h f] using lowerFn_tables_postPair_label_mem hcl hlow i l hi
        refine ⟨fun i l hi => (append_label_mem T.frame.label hc_mem ih_mem i l hi).elim
          (⟨f, List.mem_cons_self, ·⟩) (fun ⟨g, hg, hl'⟩ => ⟨g, List.mem_cons_of_mem f hg, hl'⟩),
          append_label_unique T.frame.label (lowerFn_tables_postPair_labelsUnique hcl hlow) ih_uniq
            fun i₁ j₁ l hi₁ hj₁ => ?_⟩
        obtain ⟨g, hg, hlg⟩ := ih_mem j₁ l hj₁; have hgok := List.all_eq_true.mp hok.2 g hg
        rcases hc_mem i₁ l hi₁ with rfl | ⟨a, rfl⟩ <;> rcases hlg with hgl | ⟨b, hgl⟩
        · exact hnd.1 g hg hgl.symm
        · exact lname_ne_cross hok.1 hgl.symm
        · exact lname_ne_cross hgok hgl
        · exact hnd.1 g hg (lname_inj_cross hok.1 hgok hgl).1.symm

theorem compileModule_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (lt : LegalTarget) (raBytes : Nat) (exits : List Sym) (nX : Nat) :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List T.toIsa.Hints}
      {code : List T.Directive} {bounds : List (Sym × Nat)},
      compileModule T.toIsa lt raBytes extCallees exits nX fs hints = .ok (code, bounds) →
      (fs.map Fn.name).Nodup → fs.all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        code[j]? = some (T.frame.label l) → i = j)
  | _, [], [], _, _, hcm, _, _ => by
    dsimp only [compileModule] at hcm; cases hcm; exact ⟨by simp, by simp⟩
  | _, [], _ :: _, _, _, hcm, _, _ | _, _ :: _, [], _, _, hcm, _, _ => by
    dsimp only [compileModule] at hcm; cases hcm
  | _, f :: fs, _ :: _, _, _, hcm, hnd, hok => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.all_cons, Bool.and_eq_true] at hok; dsimp only [compileModule] at hcm
    cases hs : (f.earlyOpt).body.supportsSource lt
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hcm; cases hcm
    · simp only [hs, ↓reduceIte] at hcm
      split at hcm <;> try (simp at hcm; done)
      rename_i c b hl _
      split at hcm <;> try (simp at hcm; done)
      rename_i cs bs hrest
      simp only [Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
      obtain ⟨ih_mem, ih_uniq⟩ := compileModule_code_labels hcl lt raBytes exits nX
        hrest hnd.2 hok.2
      have hc_mem := lowerFn_postPair_label_mem hcl hl
      refine ⟨fun i l hi => (append_label_mem T.frame.label hc_mem ih_mem i l hi).elim
        (⟨f, List.mem_cons_self, ·⟩) (fun ⟨g, hg, hl'⟩ => ⟨g, List.mem_cons_of_mem f hg, hl'⟩),
        append_label_unique T.frame.label (lowerFn_postPair_labelsUnique hcl hl) ih_uniq
          fun i₁ j₁ l hi₁ hj₁ => ?_⟩
      obtain ⟨g, hg, hlg⟩ := ih_mem j₁ l hj₁; have hgok := List.all_eq_true.mp hok.2 g hg
      rcases hc_mem i₁ l hi₁ with rfl | ⟨a, rfl⟩ <;> rcases hlg with hgl | ⟨b, hgl⟩
      · exact hnd.1 g hg hgl.symm
      · exact lname_ne_cross hok.1 hgl.symm
      · exact lname_ne_cross hgok hgl
      · exact hnd.1 g hg (lname_inj_cross hok.1 hgok hgl).1.symm

theorem compileModule_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    {lt : LegalTarget} {raBytes : Nat} {extCallees : List (SigEntry × Nat)}
    {exits : List Sym} {nX : Nat} {fs : List Fn} {hints : List T.toIsa.Hints}
    {code : List T.Directive} {bounds : List (Sym × Nat)}
    (hcm : compileModule T.toIsa lt raBytes extCallees exits nX fs hints = .ok (code, bounds))
    (hnd : (fs.map Fn.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j := by
  have hnd_split := List.nodup_append.mp hnd
  simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok
  obtain ⟨hmem, huniq⟩ := compileModule_code_labels hcl lt raBytes exits nX hcm hnd_split.1 hok.1
  refine append_label_unique T.frame.label huniq
    (fun i j l hi hj => nodup_getElem?_inj hnd_split.2.1 (exits_label_getElem? hcl hi)
      (exits_label_getElem? hcl hj))
    fun i₁ k₂ l hi₁ hk₂ => ?_
  have hmemE := List.mem_of_getElem? (exits_label_getElem? hcl hk₂)
  obtain ⟨f, hf, rfl | ⟨_, hl_eq⟩⟩ := hmem i₁ l hi₁
  · exact hnd_split.2.2 f.name (List.mem_map_of_mem hf) f.name hmemE rfl
  · exact lname_ne_cross (List.all_eq_true.mp hok.2 l hmemE) hl_eq.symm

theorem compileModule_labelsUnique_of_module {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (host : T.mach.Host) {lt : LegalTarget} {M : Module}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {hints : List T.toIsa.Hints} {code : List T.Directive} {bounds : List (Sym × Nat)}
    (hprog : T.mach.prog host = code ++ exits.map T.frame.label)
    (hcm : compileModule T.toIsa lt T.frame.raBytes extCallees exits nX M.fns hints =
      .ok (code, bounds))
    (hnd : M.checkNamesNodup = true) (hex_nd : exits.Nodup)
    (hex_disj : ∀ e ∈ exits, e ∉ M.fns.map Fn.name)
    (hfok : M.fns.all (fun f => fnNameOk f.name) = true) (heok : exits.all fnNameOk = true) :
    T.LabelsUnique host := by
  have hMnd := (List.nodup_append.mp (M.namesNodup_of_checkNamesNodup hnd)).1
  have hnd' : (M.fns.map Fn.name ++ exits).Nodup :=
    List.nodup_append.mpr ⟨hMnd, hex_nd, fun _ hm _ hn he => hex_disj _ hn (he ▸ hm)⟩
  have hok' : (M.fns.map Fn.name ++ exits).all fnNameOk = true := by
    simp only [List.all_append, Bool.and_eq_true, List.all_map]; exact ⟨hfok, heok⟩
  intro i j l hi hj; rw [hprog] at hi hj
  exact compileModule_labelsUnique hcl hcm hnd' hok' i j l hi hj

theorem compileModule_append_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (host : T.mach.Host)
    {lt₁ lt₂ : LegalTarget} {raBytes₁ raBytes₂ : Nat}
    {ext₁ ext₂ : List (SigEntry × Nat)} {exits₁ exits₂ : List Sym} {nX₁ nX₂ : Nat}
    {fs₁ fs₂ : List Fn} {hints₁ hints₂ : List T.toIsa.Hints}
    {code₁ code₂ : List T.Directive} {bounds₁ bounds₂ : List (Sym × Nat)}
    (hprog : T.mach.prog host = code₁ ++ code₂)
    (hcm₁ : compileModule T.toIsa lt₁ raBytes₁ ext₁ exits₁ nX₁ fs₁ hints₁ = .ok (code₁, bounds₁))
    (hcm₂ : compileModule T.toIsa lt₂ raBytes₂ ext₂ exits₂ nX₂ fs₂ hints₂ = .ok (code₂, bounds₂))
    (hnd : (fs₁.map Fn.name ++ fs₂.map Fn.name).Nodup)
    (hok : (fs₁.map Fn.name ++ fs₂.map Fn.name).all fnNameOk = true) :
    T.LabelsUnique host := by
  have hnd_split := List.nodup_append.mp hnd
  simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok
  obtain ⟨hmem₁, huniq₁⟩ := compileModule_code_labels hcl lt₁ raBytes₁ exits₁ nX₁ hcm₁
    hnd_split.1 hok.1
  obtain ⟨hmem₂, huniq₂⟩ := compileModule_code_labels hcl lt₂ raBytes₂ exits₂ nX₂ hcm₂
    hnd_split.2.1 hok.2
  intro i j l hi hj; rw [hprog] at hi hj
  refine append_label_unique T.frame.label huniq₁ huniq₂ (fun i₁ j₂ l hi₁ hj₂ => ?_) i j l hi hj
  obtain ⟨f₁, hf₁, rfl | ⟨a, rfl⟩⟩ := hmem₁ i₁ l hi₁ <;>
    obtain ⟨f₂, hf₂, hnm | ⟨b, hnm⟩⟩ := hmem₂ j₂ _ hj₂
  · exact hnd_split.2.2 f₁.name (List.mem_map_of_mem hf₁) f₂.name (List.mem_map_of_mem hf₂) hnm
  · exact lname_ne_cross (List.all_eq_true.mp hok.1 f₁ hf₁) hnm.symm
  · exact lname_ne_cross (List.all_eq_true.mp hok.2 f₂ hf₂) hnm
  · exact hnd_split.2.2 f₁.name (List.mem_map_of_mem hf₁) f₂.name (List.mem_map_of_mem hf₂)
      (lname_inj_cross (List.all_eq_true.mp hok.1 f₁ hf₁)
        (List.all_eq_true.mp hok.2 f₂ hf₂) hnm).1

/-! ## Stack bound and `compile` helper lemmas -/

theorem lookupBound_mem : ∀ {bounds : List (SigEntry × Nat)} {g : SigEntry} {v : Nat},
    lookupBound bounds g = some v → (g, v) ∈ bounds
  | [], _, _, h => by dsimp only [lookupBound] at h; cases h
  | p :: ps, g, v, h => by
    dsimp only [lookupBound] at h; simp only [List.find?] at h
    split at h
    · next heq =>
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← SigEntry.beq_iff_eq.mp heq, ← h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem p (lookupBound_mem h)

theorem lookupFnBound_mem : ∀ {bounds : List (Sym × Nat)} {g : Sym} {v : Nat},
    lookupFnBound bounds g = some v → (g, v) ∈ bounds
  | [], _, _, h => by dsimp only [lookupFnBound] at h; cases h
  | p :: ps, g, v, h => by
    dsimp only [lookupFnBound] at h; simp only [List.find?] at h
    split at h
    · next heq =>
      simp only [Option.map_some, Option.some.injEq] at h
      rw [← beq_iff_eq.mp heq, ← h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem p (lookupFnBound_mem h)

theorem calleesBound_ge {F raBytes : Nat} {bounds : List (SigEntry × Nat)} :
    ∀ {gs : List SigEntry} {n : Nat}, calleesBound F raBytes bounds gs = some n → F ≤ n
  | [], _, h => by cases h; exact Nat.le_refl _
  | _ :: _, _, h => by
    dsimp only [calleesBound] at h
    split at h
    · next bg rest _ _ => cases h; exact Nat.le_trans (by omega) (Nat.le_max_left _ rest)
    · cases h

theorem calleesBound_mem {F raBytes : Nat} {bounds : List (SigEntry × Nat)} :
    ∀ {gs : List SigEntry} {n : Nat}, calleesBound F raBytes bounds gs = some n →
      ∀ g ∈ gs, ∃ bg, lookupBound bounds g = some bg ∧ F + raBytes + bg ≤ n
  | [], _, _, _, h => nomatch h
  | _ :: _, _, h, g, hmem => by
    dsimp only [calleesBound] at h
    split at h
    · next bg rest h1 h2 =>
      cases h; rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact ⟨bg, h1, Nat.le_max_left _ _⟩
      · obtain ⟨bg', hbg', hle⟩ := calleesBound_mem h2 g hmem'
        exact ⟨bg', hbg', Nat.le_trans hle (Nat.le_max_right _ _)⟩
    · cases h

theorem checkAndBoundExtTables_spec {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {bounds : List (SigEntry × Nat)} {h : I.Hints} {ext : Rega.Ext} {fnTables : List CallTable}
    {n : Nat} (hc : checkAndBoundExtTables I raBytes exits nX bounds h ext fnTables = some n) :
    Rega.effFrame I h ext fnTables ≤ n ∧ n + raBytes ≤ 2 ^ 64 ∧
      (∀ g ∈ ext.callees, ∃ bg, lookupBound bounds g = some bg ∧
        Rega.effFrame I h ext fnTables + raBytes + bg ≤ n) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ n) := by
  dsimp only [checkAndBoundExtTables] at hc
  cases hcb : calleesBound (Rega.effFrame I h ext fnTables) raBytes bounds ext.callees with
  | none => rw [hcb] at hc; cases hc
  | some n₁ =>
    rw [hcb] at hc
    cases hex : ext.exits.all (fun g => exits.contains g) with
    | false => rw [hex] at hc; cases hc
    | true =>
      rw [hex] at hc; simp only [↓reduceIte] at hc
      let n₁' := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      change (if Nat.ble (n₁' + raBytes) (2 ^ 64) = true then some n₁' else none) = some n at hc
      cases hble : Nat.ble (n₁' + raBytes) (2 ^ 64) with
      | false => rw [hble] at hc; cases hc
      | true =>
        rw [hble] at hc; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        have hle_n : n₁ ≤ n₁' := by
          dsimp only [n₁']; cases ext.exits.isEmpty <;> simp [Nat.le_max_left]
        refine ⟨Nat.le_trans (calleesBound_ge hcb) hle_n, Nat.le_of_ble_eq_true hble,
          fun g hg => let ⟨bg, hbg, hbd⟩ := calleesBound_mem hcb g hg
            ⟨bg, hbg, Nat.le_trans hbd hle_n⟩,
          fun g hg => ⟨by simpa using List.all_eq_true.mp hex g hg, ?_⟩⟩
        have hne : ext.exits.isEmpty = false := by
          cases he : ext.exits with | nil => simp [he] at hg | cons _ _ => rfl
        dsimp only [n₁']; simp [hne, Nat.le_max_right]

theorem checkAndBoundExt_spec {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {bounds : List (SigEntry × Nat)} {h : I.Hints} {ext : Rega.Ext} {n : Nat}
    (hc : checkAndBoundExt I raBytes exits nX bounds h ext = some n) :
    Rega.effFrame I h ext ≤ n ∧ n + raBytes ≤ 2 ^ 64 ∧
      (∀ g ∈ ext.callees, ∃ bg, lookupBound bounds g = some bg ∧
        Rega.effFrame I h ext + raBytes + bg ≤ n) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ n) :=
  checkAndBoundExtTables_spec (fnTables := []) hc

theorem compileModule_cons_supportsSource {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f : Fn} {fs : List Fn} {h : I.Hints} {hs : List I.Hints}
    {res : List I.Directive × List (Sym × Nat)}
    (hok : compileModule I lt raBytes extCallees exits nX (f :: fs) (h :: hs) = .ok res) :
    (f.earlyOpt).body.supportsSource lt = true := by
  dsimp only [compileModule] at hok
  cases hs' : (f.earlyOpt).body.supportsSource lt
  · simp only [hs', Bool.false_eq_true, ↓reduceIte] at hok; cases hok
  · rfl

theorem compileModuleWithCfg_cons_mid {cfg : OptConfig} {I : Isa} {lt : LegalTarget}
    {raBytes : Nat} {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f : Fn} {fs : List Fn} {h : I.Hints} {hs : List I.Hints}
    (hsupp : (f.earlyOptWith cfg).body.supportsSource lt = true) :
    compileModuleWithCfg cfg I lt raBytes extCallees exits nX (f :: fs) (h :: hs) =
      let mf := Fn.midWithCfg cfg lt h.crossData f
      match Rega.lowerFn I h mf.ext mf,
            checkAndBoundExt I raBytes exits nX extCallees h mf.ext with
      | .ok c, some b =>
        match compileModuleWithCfg cfg I lt raBytes ((mf.sig, b) :: extCallees) exits nX fs hs with
        | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
        | .error e => .error e
      | .error e, _ => .error s!"{f.name}: {e}"
      | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow" := by
  dsimp only [compileModuleWithCfg]; simp only [hsupp, ↓reduceIte]; rfl

theorem compileModule_cons_mid {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat}
    {f : Fn} {fs : List Fn} {h : I.Hints} {hs : List I.Hints}
    (hsupp : (f.earlyOpt).body.supportsSource lt = true) :
    compileModule I lt raBytes extCallees exits nX (f :: fs) (h :: hs) =
      let mf := Fn.midWith lt h.crossData f
      match Rega.lowerFn I h mf.ext mf,
            checkAndBoundExt I raBytes exits nX extCallees h mf.ext with
      | .ok c, some b =>
        match compileModule I lt raBytes ((mf.sig, b) :: extCallees) exits nX fs hs with
        | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
        | .error e => .error e
      | .error e, _ => .error s!"{f.name}: {e}"
      | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow" := by
  dsimp only [compileModule]; simp only [hsupp, ↓reduceIte]; rfl

theorem compileWith_of_compileModule {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModule I lt raBytes extCallees exits nX fs hints = .ok (code, bounds) →
      compileWith I lt fs hints = .ok code
  | _, [], [], _, _, h => by dsimp only [compileModule] at h; cases h; rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by dsimp only [compileModule] at h; cases h
  | _, f :: fs, hint :: _, _, _, h => by
    dsimp only [compileModule] at h
    cases hs : (f.earlyOpt).body.supportsSource lt
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hs, ↓reduceIte] at h
      split at h <;> try (simp at h; done)
      rename_i c b hl _
      split at h <;> try (simp at h; done)
      rename_i cs bs hrest
      simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have h1 : compileFnWith I lt hint f = .ok (I.postPair c) := by
        dsimp only [compileFnWith, compileFnWithMid, Fn.midWith]; rw [hl]
      have h2 := compileWith_of_compileModule hrest
      dsimp only [compileWith] at h2 ⊢; dsimp only [compileList]; simp [h1, h2]

/-! ## `compileFn_correct` and `compile_sound` -/

private theorem latePipeline_spec (lt : LegalTarget) {as bs : List Ty}
    (legBody : Func as bs) (hwfL : legBody.Wf) {Γ' : Env}
    {xs' : Tup Val as} {m : Mem 64} {Q' : Post bs} {X' : XPost}
    (hmono : Func.spec Γ' legBody xs' m Q' X') :
    Func.spec Γ'
      (Func.renorm (Func.lateLoopRotate
        (Func.renorm (Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32)
          (Func.renorm (Func.lateCorePost (Func.renorm (Func.lateCorePre legBody))))))))
      xs' m Q' X' := by
  have h1 := Func.renorm_spec (Func.lateCorePre_wf hwfL) (Func.lateCorePre_spec hwfL hmono)
  have h2 := Func.renorm_spec (Func.lateCorePost_wf (Func.renorm_wf _))
    (Func.lateCorePost_spec (Func.renorm_wf _) h1)
  have h3 := Func.renorm_spec
    (Func.lateCfgPreWith_wf lt.foldAddrDisp (lt.keepsPacked v4i32) (Func.renorm_wf _))
    (Func.lateCfgPreWith_spec lt.foldAddrDisp (lt.keepsPacked v4i32) (Func.renorm_wf _) h2)
  exact Func.renorm_spec (Func.lateLoopRotate_wf (Func.renorm_wf _))
    (Func.lateLoopRotate_spec (Func.renorm_wf _) h3)

private theorem legalEnv_elim_mid {lt : LegalTarget} {f : Fn} {Γ_src : Env}
    (hiso : ∀ as bs xs m P E, Γ_src f.name as bs xs m P E → as = f.as ∧ bs = f.rs)
    {xs' : Tup Val (lt.legalSig f.as)} {m : Mem 64} {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (h : legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs) xs' m Q' X') :
    ∃ (xs : Tup Val f.as) (P : Post f.rs) (E : XPost),
      encodeTup lt f.as xs = xs' ∧ (∀ r m₁, legalPost lt P r m₁ → Q' r m₁) ∧
      (∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁) ∧
      Γ_src f.name f.as f.rs xs m P E := by
  rcases h with ⟨as, bs, has, hbs, xs, P, E, hxs, hQ, hX, hΓ⟩
  obtain ⟨rfl, rfl⟩ := hiso as bs xs m P E hΓ
  refine ⟨xs, P, E, by simpa only [cast_eq] using hxs, fun r m₁ hp => ?_, hX, hΓ⟩
  have := hQ r m₁ hp; rwa [cast_eq] at this

private theorem midBody_iso_spec {lt : LegalTarget} {f : Fn} {Γ_src : Env}
    {body : Func (lt.legalSig f.as) (lt.legalSig f.rs)}
    (hmid : ∀ {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)},
      encodeTup lt f.as xs = xs' →
      ∀ {m : Mem 64} {P : Post f.rs} {E : XPost} {Q' : Post (lt.legalSig f.rs)} {X' : XPost},
      (∀ r m₁, legalPost lt P r m₁ → Q' r m₁) →
      (∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁) →
      Func.spec Γ_src f.body xs m P E → Func.spec (legalEnv lt Γ_src) body xs' m Q' X')
    (hiso : ∀ as bs xs m P E, Γ_src f.name as bs xs m P E → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E, Γ_src f.name f.as f.rs xs m P E → Func.spec Γ_src f.body xs m P E) :
    ∀ xs' m Q' X',
      legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs) xs' m Q' X' →
      Func.spec (legalEnv lt Γ_src) body xs' m Q' X' := by
  intro xs' m Q' X' h
  obtain ⟨xs, P, E, hxs, hQ, hX, hΓ⟩ := legalEnv_elim_mid hiso h
  exact hmid hxs hQ hX (hsound xs m P E hΓ)

private theorem ofModule_sig_iso {M : Module} (hnd : M.namesNodup) {f : Fn} (hf : f ∈ M.fns)
    (Γ : Env) :
    ∀ as bs xs m P E', Env.ofModule M Γ f.name as bs xs m P E' → as = f.as ∧ bs = f.rs :=
  fun as bs xs m P E' h => by
    by_cases he : (as, bs) = (f.as, f.rs)
    · exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · exact absurd h (Env.ofModule_empty_off_sig hnd Γ hf he xs m P E')

theorem fn_mid_wf {lt : LegalTarget} {f : Fn} (_hwf : f.Wf) : (f.mid lt).Wf := by
  dsimp only [Fn.mid, Fn.midFromEarly, Fn.Wf]; rw [Fn.midStage_eq]; exact Func.renorm_wf _

theorem fn_mid_spec {lt : LegalTarget} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSource lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (f.mid lt).body xs' m Q' X' := by
  subst hxs
  have hwf₁ : (f.earlyOpt).body.Wf := Func.earlyOpt_wf hwf
  have hopt : Func.spec Γ (f.earlyOpt).body xs m P E := Func.earlyOpt_spec hwf hs
  have hmono := Func.spec_mono (legalEnv lt Γ) (Func.legal lt (f.earlyOpt).body)
    (encodeTup lt f.as xs) m (legalPost lt P) Q' (legalXPost lt E) X' hQ hX
    (Func.legal_spec lt (f.earlyOpt).body hwf₁ hsupp Γ xs m P E hopt)
  have hs4 := latePipeline_spec lt (Func.legal lt (f.earlyOpt).body) (Func.legal_wf lt hwf₁) hmono
  have h5 := Func.renorm_spec (Func.lateCondThread_wf (Func.renorm_wf _))
    (Func.lateCondThread_spec (Func.renorm_wf _) hs4)
  dsimp only [Fn.mid, Fn.midFromEarly]
  exact (congrArg (fun b => Func.spec (legalEnv lt Γ) b (encodeTup lt f.as xs) m Q' X')
    (Fn.midStage_eq lt f.earlyOpt)).mpr h5

theorem compileFn_correct_iso (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn) (Γ_src : Env)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (f.mid lt) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hiso : ∀ as bs xs m P E', Γ_src f.name as bs xs m P E' → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E', Γ_src f.name f.as f.rs xs m P E' → Func.spec Γ_src f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γ_src g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX :=
  fnSpec_of_spec (midBody_iso_spec (fn_mid_spec hwf hsupp Γ_src) hiso hsound)
    (PostPairOk.lowerFn_correct host hints E (f.mid lt) (legalEnv lt Γ_src) n nX bound
      (fn_mid_wf hwf) hl hc hu hfr hn hcal hex)

theorem fn_midWith_sig (lt : LegalTarget) (cd : List Nat) (f : Fn) :
    (Fn.midWith lt cd f).sig = (f.mid lt).sig := rfl

theorem fn_midWith_wf {lt : LegalTarget} {cd : List Nat} {f : Fn} (hwf : f.Wf) :
    (Fn.midWith lt cd f).Wf := by
  dsimp only [Fn.midWith, Fn.midFromEarlyWith, Fn.Wf]
  by_cases hcd : cd.isEmpty
  · simp only [hcd, ↓reduceIte]; exact fn_mid_wf hwf
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact fn_mid_wf hwf
    | some p => rcases p with ⟨_, _, _⟩; dsimp only; rw [Fn.midStageWith_eq]; exact Func.renorm_wf _

theorem fn_midWith_spec {lt : LegalTarget} {cd : List Nat} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSource lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (Fn.midWith lt cd f).body xs' m Q' X' := by
  dsimp only [Fn.midWith, Fn.midFromEarlyWith, Fn.earlyOpt]
  by_cases hcd : cd.isEmpty
  · simp only [hcd, ↓reduceIte]; exact fn_mid_spec hwf hsupp Γ hxs hQ hX hs
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact fn_mid_spec hwf hsupp Γ hxs hQ hX hs
    | some p =>
      rcases p with ⟨p1, p2, p34?⟩; subst hxs
      have hwf₁ : (Func.earlyOpt f.body).Wf := Func.earlyOpt_wf hwf
      have hopt : Func.spec Γ (Func.earlyOpt f.body) xs m P E := Func.earlyOpt_spec hwf hs
      have hmono := Func.spec_mono (legalEnv lt Γ) (Func.legal lt (Func.earlyOpt f.body))
        (encodeTup lt f.as xs) m (legalPost lt P) Q' (legalXPost lt E) X' hQ hX
        (Func.legal_spec lt (Func.earlyOpt f.body) hwf₁ hsupp Γ xs m P E hopt)
      have hs4 := latePipeline_spec lt (Func.legal lt (Func.earlyOpt f.body))
        (Func.legal_wf lt hwf₁) hmono
      have h5 := Func.renorm_spec
        (Func.lateCondThreadWith_wf (some (p1, p2)) p34? (Func.renorm_wf _))
        (Func.lateCondThreadWith_spec (some (p1, p2)) p34? (Func.renorm_wf _) hs4)
      dsimp only; rw [Fn.midStageWith_eq]; exact h5

theorem compileFnWith_correct_iso (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn) (Γ_src : Env)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (Fn.midWith lt hints.crossData f) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hiso : ∀ as bs xs m P E', Γ_src f.name as bs xs m P E' → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E', Γ_src f.name f.as f.rs xs m P E' → Func.spec Γ_src f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γ_src g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX :=
  fnSpec_of_spec (midBody_iso_spec (fn_midWith_spec hwf hsupp Γ_src) hiso hsound)
    (PostPairOk.lowerFn_correct host hints E (Fn.midWith lt hints.crossData f)
      (legalEnv lt Γ_src) n nX bound (fn_midWith_wf hwf) hl hc hu hfr hn hcal hex)

theorem compileFnWith_correct (T : Target) [PostPairOk T] (host : T.mach.Host) (lt : LegalTarget)
    (M : Module) (hnd : M.namesNodup) {f : Fn} (hf : f ∈ M.fns)
    (hints : T.toIsa.Hints) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hl : compileFnWith T.toIsa lt hints f = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints (Fn.midWith lt hints.crossData f).ext ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hsound : ∀ xs m P E',
      Env.ofModule M Γ f.name f.as f.rs xs m P E' → Func.wp (Env.ofModule M Γ) f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ (Fn.midWith lt hints.crossData f).ext.callees →
      T.FnSpec host g (legalEnv lt (Env.ofModule M Γ) g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints (Fn.midWith lt hints.crossData f).ext +
        T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ (Fn.midWith lt hints.crossData f).ext.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt (Env.ofModule M Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX := by
  dsimp only [compileFnWith, compileFnWithMid] at hl
  cases hlow : Rega.lowerFn T.toIsa hints (Fn.midWith lt hints.crossData f).ext
      (Fn.midWith lt hints.crossData f) with
  | error _ => simp [hlow] at hl
  | ok _ =>
    simp only [hlow, Except.ok.injEq] at hl; subst hl
    exact compileFnWith_correct_iso T host lt hints (Fn.midWith lt hints.crossData f).ext f
      (Env.ofModule M Γ) n nX bound hwf hsupp hlow hc hu hfr hn (ofModule_sig_iso hnd hf Γ)
      hsound hcal hex

theorem fn_midWithCfg_sig (cfg : OptConfig) (lt : LegalTarget) (cd : List Nat) (f : Fn) :
    (Fn.midWithCfg cfg lt cd f).sig = (f.mid lt).sig := rfl

private theorem fn_midStageWithCfg_wf (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    (Fn.midStageWithCfg cfg lt p12? p34? ef).body.Wf := by
  rw [Fn.midStageWithCfg_eq]; cases !cfg.enableLate <;> exact Func.renorm_wf _

private theorem fn_midStageWithCfg_spec (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOptWith cfg).body.supportsSource lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (Fn.midStageWithCfg cfg lt p12? p34? (f.earlyOptWith cfg)).body
      xs' m Q' X' := by
  subst hxs
  have hwf₁ := Func.earlyOptWith_wf cfg hwf
  have hmono := Func.spec_mono (legalEnv lt Γ) (Func.legal lt (Func.earlyOptWith cfg f.body))
    (encodeTup lt f.as xs) m (legalPost lt P) Q' (legalXPost lt E) X' hQ hX
    (Func.legal_spec lt _ hwf₁ hsupp Γ xs m P E (Func.earlyOptWith_spec cfg hwf hs))
  rw [Fn.midStageWithCfg_eq]; dsimp only [Fn.earlyOptWith]
  by_cases hl : cfg.enableLate = true
  · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 := Func.renorm_spec (Func.lateCorePreWith_wf cfg (Func.legal_wf lt hwf₁))
      (Func.lateCorePreWith_spec cfg (Func.legal_wf lt hwf₁) hmono)
    have h2 := Func.renorm_spec (Func.lateCorePostWith_wf cfg (Func.renorm_wf _))
      (Func.lateCorePostWith_spec cfg (Func.renorm_wf _) h1)
    have h3 := Func.renorm_spec
      (Func.lateCfgPreWithCfg_wf cfg lt.foldAddrDisp (lt.keepsPacked v4i32) (Func.renorm_wf _))
      (Func.lateCfgPreWithCfg_spec cfg lt.foldAddrDisp (lt.keepsPacked v4i32) (Func.renorm_wf _) h2)
    have h4 := Func.renorm_spec (Func.lateLoopRotateWith_wf cfg (Func.renorm_wf _))
      (Func.lateLoopRotateWith_spec cfg (Func.renorm_wf _) h3)
    exact Func.renorm_spec (Func.lateCondThreadWithCfg_wf cfg p12? p34? (Func.renorm_wf _))
      (Func.lateCondThreadWithCfg_spec cfg p12? p34? (Func.renorm_wf _) h4)
  · simp only [hl, Bool.not_false, ↓reduceIte]; exact Func.renorm_spec (Func.legal_wf lt hwf₁) hmono

theorem fn_midWithCfg_wf {cfg : OptConfig} {lt : LegalTarget} {cd : List Nat} {f : Fn}
    (_hwf : f.Wf) : (Fn.midWithCfg cfg lt cd f).Wf := by
  dsimp only [Fn.midWithCfg, Fn.midFromEarlyWithCfg, Fn.Wf]
  split
  · exact fn_midStageWithCfg_wf cfg lt none none _
  · cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact fn_midStageWithCfg_wf cfg lt none none _
    | some p => exact fn_midStageWithCfg_wf cfg lt (some (p.1, p.2.1)) p.2.2 _

theorem fn_midWithCfg_spec {cfg : OptConfig} {lt : LegalTarget} {cd : List Nat} {f : Fn}
    (hwf : f.Wf) (hsupp : (f.earlyOptWith cfg).body.supportsSource lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (Fn.midWithCfg cfg lt cd f).body xs' m Q' X' := by
  dsimp only [Fn.midWithCfg, Fn.midFromEarlyWithCfg]
  split
  · exact fn_midStageWithCfg_spec cfg lt none none hwf hsupp Γ hxs hQ hX hs
  · cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact fn_midStageWithCfg_spec cfg lt none none hwf hsupp Γ hxs hQ hX hs
    | some p =>
      exact fn_midStageWithCfg_spec cfg lt (some (p.1, p.2.1)) p.2.2 hwf hsupp Γ hxs hQ hX hs

theorem compileFnWithCfg_correct_iso (cfg : OptConfig) (T : Target) [PostPairOk T]
    (host : T.mach.Host) (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn)
    (Γ_src : Env) (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOptWith cfg).body.supportsSource lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (Fn.midWithCfg cfg lt hints.crossData f) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hiso : ∀ as bs xs m P E', Γ_src f.name as bs xs m P E' → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E', Γ_src f.name f.as f.rs xs m P E' → Func.spec Γ_src f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γ_src g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX :=
  fnSpec_of_spec (midBody_iso_spec (fn_midWithCfg_spec hwf hsupp Γ_src) hiso hsound)
    (PostPairOk.lowerFn_correct host hints E (Fn.midWithCfg cfg lt hints.crossData f)
      (legalEnv lt Γ_src) n nX bound (fn_midWithCfg_wf hwf) hl hc hu hfr hn hcal hex)

theorem compileFnWithCfg_correct (cfg : OptConfig) (T : Target) [PostPairOk T]
    (host : T.mach.Host) (lt : LegalTarget) (M : Module) (hnd : M.namesNodup) {f : Fn}
    (hf : f ∈ M.fns) (hints : T.toIsa.Hints) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOptWith cfg).body.supportsSource lt = true)
    (hl : compileFnWithCfg cfg T.toIsa lt hints f = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints (Fn.midWithCfg cfg lt hints.crossData f).ext ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hsound : ∀ xs m P E',
      Env.ofModule M Γ f.name f.as f.rs xs m P E' → Func.wp (Env.ofModule M Γ) f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ (Fn.midWithCfg cfg lt hints.crossData f).ext.callees →
      T.FnSpec host g (legalEnv lt (Env.ofModule M Γ) g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints (Fn.midWithCfg cfg lt hints.crossData f).ext +
        T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ (Fn.midWithCfg cfg lt hints.crossData f).ext.exits →
      T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt (Env.ofModule M Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX := by
  dsimp only [compileFnWithCfg, compileFnWithMid] at hl
  cases hlow : Rega.lowerFn T.toIsa hints (Fn.midWithCfg cfg lt hints.crossData f).ext
      (Fn.midWithCfg cfg lt hints.crossData f) with
  | error _ => simp [hlow] at hl
  | ok _ =>
    simp only [hlow, Except.ok.injEq] at hl; subst hl
    exact compileFnWithCfg_correct_iso cfg T host lt hints
      (Fn.midWithCfg cfg lt hints.crossData f).ext f (Env.ofModule M Γ) n nX bound
      hwf hsupp hlow hc hu hfr hn (ofModule_sig_iso hnd hf Γ) hsound hcal hex

theorem compileFn_correct (T : Target) [PostPairOk T] (host : T.mach.Host) (lt : LegalTarget)
    (M : Module) (hnd : M.namesNodup) {f : Fn} (hf : f ∈ M.fns)
    (hints : T.toIsa.Hints) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSource lt = true)
    (hl : compileFn T.toIsa lt hints f = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints (f.mid lt).ext ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hsound : ∀ xs m P E',
      Env.ofModule M Γ f.name f.as f.rs xs m P E' → Func.wp (Env.ofModule M Γ) f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ (f.mid lt).ext.callees →
      T.FnSpec host g (legalEnv lt (Env.ofModule M Γ) g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints (f.mid lt).ext + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ (f.mid lt).ext.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt (Env.ofModule M Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX := by
  dsimp only [compileFn, compileFnWithMid] at hl
  cases hlow : Rega.lowerFn T.toIsa hints (f.mid lt).ext (f.mid lt) with
  | error _ => simp [hlow] at hl
  | ok _ =>
    simp only [hlow, Except.ok.injEq] at hl; subst hl
    exact compileFn_correct_iso T host lt hints (f.mid lt).ext f (Env.ofModule M Γ) n nX bound
      hwf hsupp hlow hc hu hfr hn (ofModule_sig_iso hnd hf Γ) hsound hcal hex

theorem find?_pred {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, xs.find? p = some x → p x = true
  | [], _, h => by simp at h
  | y :: _, _, h => by
    simp only [List.find?] at h
    cases hp : p y
    · simp [hp] at h; exact find?_pred h
    · simp [hp] at h; subst h; exact hp

theorem defined_of_lowerFn {T : Target} {host : T.mach.Host}
    {hints : T.toIsa.Hints} {E : Rega.Ext} {f : Fn} {code : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E f = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) : T.Defined host f.name := by
  have hhd := lowerFn_tables_head_eq (tables := []) hl
  cases code with
  | nil => simp at hhd
  | cons _ _ => simp at hhd; subst hhd; exact ⟨k₀, (List.IsInfixAt.cons hc).1⟩

private theorem defined_of_postPair_aux {T : Target} {host : T.mach.Host}
    {f : Fn} {origCode : List T.Directive} {k₀ : Nat}
    (hhd : origCode.head? = some (T.frame.label f.name))
    (hlmem : T.frame.label f.name ∈ origCode → T.frame.label f.name ∈ T.toIsa.postPair origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀) : T.Defined host f.name := by
  have hmem0 : T.frame.label f.name ∈ origCode := by
    cases origCode with | nil => simp at hhd | cons _ _ => simp at hhd; subst hhd; simp
  obtain ⟨i, hi⟩ := List.getElem?_of_mem (hlmem hmem0)
  have hilt : i < (T.toIsa.postPair origCode).length := by
    cases Nat.lt_or_ge i (T.toIsa.postPair origCode).length with
    | inl h => exact h | inr h => simp [List.getElem?_eq_none h] at hi
  rw [List.getElem?_eq_getElem hilt] at hi
  exact ⟨k₀ + i, (List.isInfixAt_iff_getElem?.mp hc i hilt).trans hi⟩

theorem defined_of_lowerFn_postPair {T : Target} [PostPairOk T] {host : T.mach.Host}
    {hints : T.toIsa.Hints} {E : Rega.Ext} {f : Fn} {origCode : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E f = .ok origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀) : T.Defined host f.name :=
  defined_of_postPair_aux (lowerFn_tables_head_eq (tables := []) hl)
    (PostPairOk.label_mem (T := T) origCode f.name) hc

theorem defined_of_lowerFn_tables_postPair {T : Target} [PostPairOkTables T] {host : T.mach.Host}
    {hints : T.toIsa.Hints} {E : Rega.Ext} {tables : List CallTable} {f : Fn}
    {origCode : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀) : T.Defined host f.name :=
  defined_of_postPair_aux (lowerFn_tables_head_eq hl)
    (PostPairOkTables.label_mem (T := T) origCode f.name) hc

private theorem acyc_step_sound {T : Target} {host : T.mach.Host} {lt : LegalTarget}
    {M : Module} {Γ : Env} {exits : List Sym} {nX b : Nat}
    (f mf : Fn) {fs : List Fn} {extCallees : List (SigEntry × Nat)}
    {bs : List (Sym × Nat)} {eff : Nat}
    (hmsig : mf.sig.1 = f.name) (hfsnd : f.name ∉ fs.map Fn.name)
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (hcal_b : ∀ g ∈ mf.ext.callees, ∃ bg, lookupBound extCallees g = some bg ∧
      eff + T.frame.raBytes + bg ≤ b)
    (hex_b : ∀ g ∈ mf.ext.exits, g ∈ exits ∧ nX ≤ b)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_eq : ∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ extCallees, p.1.1 ∉ (f :: fs).map Fn.name)
    (hfdef : T.Defined host f.name)
    (hmsig_ab : mf.sig = (f.name, lt.legalSig f.as, lt.legalSig f.rs))
    (hfspec_mk : ∀ (bound : Sym → Nat),
      (∀ g as bs', (g, as, bs') ∈ mf.ext.callees →
        T.FnSpec host g (legalEnv lt (Env.ofModule M Γ) g as bs') (bound g) nX ∧
        eff + T.frame.raBytes + bound g ≤ b) →
      (∀ g ∈ mf.ext.exits, T.Defined host g ∧ nX ≤ b) →
      T.FnSpec host f.name
        (legalEnv lt (Env.ofModule M Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs)) b nX)
    (hrec :
      (∀ q ∈ (mf.sig, b) :: extCallees,
        T.FnSpec host q.1.1 (legalEnv lt (Env.ofModule M Γ) q.1.1 q.1.2.1 q.1.2.2) q.2 nX) →
      (∀ q₁ ∈ (mf.sig, b) :: extCallees, ∀ q₂ ∈ (mf.sig, b) :: extCallees,
        q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2) →
      (∀ q ∈ (mf.sig, b) :: extCallees, q.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bs, ∃ g ∈ fs, p.1 = g.name ∧ T.Defined host p.1 ∧
        T.FnSpec host p.1
          (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig g.as) (lt.legalSig g.rs)) p.2 nX) :
    ∀ p ∈ (f.name, b) :: bs, ∃ g ∈ f :: fs, p.1 = g.name ∧ T.Defined host p.1 ∧
      T.FnSpec host p.1
        (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig g.as) (lt.legalSig g.rs)) p.2 nX := by
  let bound : Sym → Nat := fun g =>
    match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0
  have hcal : ∀ g as bs', (g, as, bs') ∈ mf.ext.callees →
      T.FnSpec host g (legalEnv lt (Env.ofModule M Γ) g as bs') (bound g) nX ∧
      eff + T.frame.raBytes + bound g ≤ b := by
    intro g as bs' hg; obtain ⟨bg, hlk, hle⟩ := hcal_b (g, as, bs') hg
    have hmem := lookupBound_mem hlk
    have hbd_eq : bound g = bg := by
      dsimp only [bound]
      cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
      | none => have hnot := List.find?_eq_none.mp hfnd _ hmem; simp at hnot
      | some q =>
        exact hext_eq q (List.mem_of_find?_eq_some hfnd) _ hmem
          (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))
    rw [hbd_eq]; exact ⟨hext _ hmem, hle⟩
  have hex : ∀ g ∈ mf.ext.exits, T.Defined host g ∧ nX ≤ b :=
    fun g hg => ⟨hexits g (hex_b g hg).1, (hex_b g hg).2⟩
  have hfspec := hfspec_mk bound hcal hex
  intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨f, List.mem_cons_self, rfl, hfdef, hfspec⟩
  · have hext' : ∀ q ∈ (mf.sig, b) :: extCallees,
        T.FnSpec host q.1.1 (legalEnv lt (Env.ofModule M Γ) q.1.1 q.1.2.1 q.1.2.2) q.2 nX := by
      intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hmsig_ab]; exact hfspec
      · exact hext q hq'
    have hext_disj' : ∀ q ∈ (mf.sig, b) :: extCallees, q.1.1 ∉ fs.map Fn.name := by
      intro q hq hm; rcases List.mem_cons.mp hq with rfl | hq'
      · rw [hmsig] at hm; exact hfsnd hm
      · exact hext_disj q hq' (List.mem_cons_of_mem f.name hm)
    have hext_eq' : ∀ q₁ ∈ (mf.sig, b) :: extCallees, ∀ q₂ ∈ (mf.sig, b) :: extCallees,
        q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2 := by
      intro q₁ hq₁ q₂ hq₂ hsym
      rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;> rcases List.mem_cons.mp hq₂ with rfl | hq₂'
      · rfl
      · rw [hmsig] at hsym; exact absurd (hsym.symm ▸ List.mem_cons_self) (hext_disj q₂ hq₂')
      · rw [hmsig] at hsym; exact absurd (hsym ▸ List.mem_cons_self) (hext_disj q₁ hq₁')
      · exact hext_eq q₁ hq₁' q₂ hq₂' hsym
    obtain ⟨g, hg, heqn, hgdef, hgspec⟩ := hrec hext' hext_eq' hext_disj' p hp'
    exact ⟨g, List.mem_cons_of_mem f hg, heqn, hgdef, hgspec⟩

private theorem compile_sound_aux (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (M : Module) (Γ : Env) (hnd : M.namesNodup)
    (exits : List Sym) (nX : Nat) (hexits : ∀ g ∈ exits, T.Defined host g) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints = .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host → (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, f ∈ M.fns ∧ f.Wf ∧ (f.earlyOpt).body.supportsSource lt = true ∧
        ∀ xs m P E, Env.ofModule M Γ f.name f.as f.rs xs m P E →
          Func.wp (Env.ofModule M Γ) f.body xs m P E) →
      (∀ p ∈ extCallees,
        T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpec host p.1
          (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModule] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModule] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfM, hfwf, hfsupp, hfwp⟩ := hfns f List.mem_cons_self
    rw [compileModule_cons_mid hfsupp] at hcm; dsimp only at hcm
    cases hl : Rega.lowerFn T.toIsa hint (Fn.midWith lt hint.crossData f).ext
        (Fn.midWith lt hint.crossData f) with
    | error _ => simp [hl] at hcm
    | ok c =>
      cases hchk : checkAndBoundExt T.toIsa T.frame.raBytes exits nX extCallees hint
          (Fn.midWith lt hint.crossData f).ext with
      | none => simp [hl, hchk] at hcm
      | some b =>
        simp only [hl, hchk] at hcm
        cases hrest : compileModule T.toIsa lt T.frame.raBytes
            (((Fn.midWith lt hint.crossData f).sig, b) :: extCallees) exits nX fs hints with
        | error _ => simp [hrest] at hcm
        | ok res =>
          rcases res with ⟨cs, bs⟩
          simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
          obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
          obtain ⟨hfr, hn, hcal_b, hex_b⟩ := checkAndBoundExt_spec hchk
          exact acyc_step_sound f (Fn.midWith lt hint.crossData f) rfl hfsnd'.1 hexits hcal_b hex_b
            hext hext_eq hext_disj
            (defined_of_lowerFn_postPair (f := Fn.midWith lt hint.crossData f) hl hc_inf) rfl
            (fun bound hcal hex => compileFnWith_correct T host lt M hnd hfM hint Γ b nX bound
              hfwf hfsupp (by dsimp only [compileFnWith, compileFnWithMid]; rw [hl]) hc_inf hu
              hfr hn hfwp hcal hex)
            (fun he' hq' hd' => compile_sound_aux T host lt M Γ hnd exits nX hexits hrest hcs_inf
              hu hfsnd'.2 (fun g hg => hfns g (List.mem_cons_of_mem f hg)) he' hq' hd') p hp

theorem compile_sound (T : Target) [PostPairOk T] (host : T.mach.Host) (lt : LegalTarget)
    (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (hints : List T.toIsa.Hints) (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModule T.toIsa lt T.frame.raBytes extCallees exits nX M.fns hints =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined host g) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpec host p.1
        (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX := by
  have hMod := (Module.moduleOk_of_checkAcyclic hacyc hwf hwp).ofModule
  exact compile_sound_aux T host lt M Γ hMod.nodup exits nX hexits hcm hc hu
    (List.nodup_append.mp hMod.nodup).1
    (fun f hf => let ⟨pre, post, hs⟩ := List.mem_iff_append.mp hf
      ⟨hf, hwf f hf, hsupp f hf, (hMod.fnsOk pre f post hs).2.2⟩)
    hext hext_uniq.1 hext_uniq.2

private theorem compile_soundWithCfg_aux (cfg : OptConfig) (T : Target) [PostPairOk T]
    (host : T.mach.Host) (lt : LegalTarget) (M : Module) (Γ : Env) (hnd : M.namesNodup)
    (exits : List Sym) (nX : Nat) (hexits : ∀ g ∈ exits, T.Defined host g) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModuleWithCfg cfg T.toIsa lt T.frame.raBytes extCallees exits nX fs hints =
        .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host → (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, f ∈ M.fns ∧ f.Wf ∧ (f.earlyOptWith cfg).body.supportsSource lt = true ∧
        ∀ xs m P E, Env.ofModule M Γ f.name f.as f.rs xs m P E →
          Func.wp (Env.ofModule M Γ) f.body xs m P E) →
      (∀ p ∈ extCallees,
        T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpec host p.1
          (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModuleWithCfg] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModuleWithCfg] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfM, hfwf, hfsupp, hfwp⟩ := hfns f List.mem_cons_self
    rw [compileModuleWithCfg_cons_mid hfsupp] at hcm; dsimp only at hcm
    cases hl : Rega.lowerFn T.toIsa hint (Fn.midWithCfg cfg lt hint.crossData f).ext
        (Fn.midWithCfg cfg lt hint.crossData f) with
    | error _ => simp [hl] at hcm
    | ok c =>
      cases hchk : checkAndBoundExt T.toIsa T.frame.raBytes exits nX extCallees hint
          (Fn.midWithCfg cfg lt hint.crossData f).ext with
      | none => simp [hl, hchk] at hcm
      | some b =>
        simp only [hl, hchk] at hcm
        cases hrest : compileModuleWithCfg cfg T.toIsa lt T.frame.raBytes
            (((Fn.midWithCfg cfg lt hint.crossData f).sig, b) :: extCallees) exits nX fs hints with
        | error _ => simp [hrest] at hcm
        | ok res =>
          rcases res with ⟨cs, bs⟩
          simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
          obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
          obtain ⟨hfr, hn, hcal_b, hex_b⟩ := checkAndBoundExt_spec hchk
          exact acyc_step_sound f (Fn.midWithCfg cfg lt hint.crossData f) rfl hfsnd'.1 hexits
            hcal_b hex_b hext hext_eq hext_disj
            (defined_of_lowerFn_postPair (f := Fn.midWithCfg cfg lt hint.crossData f) hl hc_inf) rfl
            (fun bound hcal hex => compileFnWithCfg_correct cfg T host lt M hnd hfM hint Γ b nX
              bound hfwf hfsupp (by dsimp only [compileFnWithCfg, compileFnWithMid]; rw [hl])
              hc_inf hu hfr hn hfwp hcal hex)
            (fun he' hq' hd' => compile_soundWithCfg_aux cfg T host lt M Γ hnd exits nX hexits
              hrest hcs_inf hu hfsnd'.2 (fun g hg => hfns g (List.mem_cons_of_mem f hg))
              he' hq' hd') p hp

theorem compile_soundWithCfg (cfg : OptConfig) (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (hints : List T.toIsa.Hints) (code : List T.Directive)
    (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleWithCfg cfg T.toIsa lt T.frame.raBytes extCallees exits nX M.fns hints =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOptWith cfg).body.supportsSource lt = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined host g) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpec host p.1
        (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX := by
  have hMod := (Module.moduleOk_of_checkAcyclic hacyc hwf hwp).ofModule
  exact compile_soundWithCfg_aux cfg T host lt M Γ hMod.nodup exits nX hexits hcm hc hu
    (List.nodup_append.mp hMod.nodup).1
    (fun f hf => let ⟨pre, post, hs⟩ := List.mem_iff_append.mp hf
      ⟨hf, hwf f hf, hsupp f hf, (hMod.fnsOk pre f post hs).2.2⟩)
    hext hext_uniq.1 hext_uniq.2

theorem fn_eq_of_mem_fns : ∀ {fns : List Fn}, (fns.map Fn.name).Nodup →
    ∀ {f g : Fn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hnm => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hnm.symm (hnd.1 g hg')
    · exact absurd hnm (hnd.1 f hf')
    · exact fn_eq_of_mem_fns hnd.2 hf' hg' hnm

/-! ## Check-result extractors, `TargetLayout`, `Compiled`, and `compileChecked` -/

theorem bound_le_of_all {D : Type} {res : Except String (List D × List (Sym × Nat))}
    {c : List D} {b : List (Sym × Nat)} {maxBound : Nat}
    (hres : res = .ok (c, b)) (hle : b.all (fun p => Nat.ble p.2 maxBound) = true) (nm : Sym) :
    (lookupFnBound (extractBounds res) nm).getD 0 ≤ maxBound := by
  subst hres; unfold extractBounds
  cases hlk : lookupFnBound b nm with
  | none => simp
  | some v =>
    simpa using Nat.le_of_ble_eq_true (List.all_eq_true.mp hle (nm, v) (lookupFnBound_mem hlk))

theorem bound_mem_of_all {D : Type} {res : Except String (List D × List (Sym × Nat))}
    {c : List D} {b : List (Sym × Nat)} {fnNames : List Sym}
    (hres : res = .ok (c, b)) (hmem : fnNames.all (fun nm => (lookupFnBound b nm).isSome) = true)
    {nm : Sym} (hnm : nm ∈ fnNames) :
    (nm, (lookupFnBound (extractBounds res) nm).getD 0) ∈ extractBounds res := by
  subst hres; unfold extractBounds
  have hall := List.all_eq_true.mp hmem nm hnm
  cases hlk : lookupFnBound b nm with
  | none => simp [hlk] at hall
  | some _ => exact lookupFnBound_mem hlk

theorem checkCompileResult_parts {D : Type} {label : Sym → D} {progSmall : List D → Bool}
    {res : Except String (List D × List (Sym × Nat))} {fnNames exits : List Sym} {maxBound : Nat}
    (h : checkCompileResult label progSmall res fnNames exits maxBound = true) :
    res = .ok (extractCode res, extractBounds res) ∧ fnNames.all fnNameOk = true ∧
      exits.all fnNameOk = true ∧ (fnNames ++ exits).Nodup ∧
      progSmall (extractCode res ++ exits.map label) = true ∧
      (extractBounds res).all (fun p => Nat.ble p.2 maxBound) = true ∧
      fnNames.all (fun nm => (lookupFnBound (extractBounds res) nm).isSome) = true := by
  cases res with
  | error _ => dsimp only [checkCompileResult] at h; cases h
  | ok cb =>
    rcases cb with ⟨c, b⟩; dsimp only [checkCompileResult] at h
    simp only [Bool.and_eq_true] at h; unfold extractCode extractBounds
    exact ⟨rfl, h.1.1.1.1.1, h.1.1.1.1.2, stringsNodup_nodup h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem extractResult_eq {D : Type} {label : Sym → D} {progSmall : List D → Bool}
    {res : Except String (List D × List (Sym × Nat))} {fnNames exits : List Sym} {maxBound : Nat}
    (h : checkCompileResult label progSmall res fnNames exits maxBound = true) :
    res = .ok (extractCode res, extractBounds res) := (checkCompileResult_parts h).1

theorem checkWithLabels_parts {D : Type} {label : Sym → D} {labelsNodup progSmall : List D → Bool}
    {res : Except String (List D × List (Sym × Nat))} {fnNames exits : List Sym} {maxBound : Nat}
    (h : checkCompileResultWithLabels label labelsNodup progSmall res
      fnNames exits maxBound = true) :
    res = .ok (extractCode res, extractBounds res) ∧
      labelsNodup (extractCode res ++ exits.map label) = true ∧
      progSmall (extractCode res ++ exits.map label) = true ∧
      (extractBounds res).all (fun p => Nat.ble p.2 maxBound) = true ∧
      fnNames.all (fun nm => (lookupFnBound (extractBounds res) nm).isSome) = true := by
  cases res with
  | error _ => dsimp only [checkCompileResultWithLabels] at h; cases h
  | ok cb =>
    rcases cb with ⟨c, b⟩; dsimp only [checkCompileResultWithLabels] at h
    simp only [Bool.and_eq_true] at h; unfold extractCode extractBounds
    exact ⟨rfl, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

structure TargetLayout (T : Target) where
  progSmall : List T.Directive → Bool
  layoutOf : (prog : List T.Directive) → progSmall prog = true → T.mach.Host
  prog_layoutOf : ∀ (prog : List T.Directive) (h : progSmall prog = true),
    T.mach.prog (layoutOf prog h) = prog
  labelsNodup : List T.Directive → Bool
  labelsUnique_layoutOf : ∀ {prog : List T.Directive} (h : progSmall prog = true),
    labelsNodup prog = true → T.LabelsUnique (layoutOf prog h)

@[expose] def TargetLayout.ofClean {T : Target} (progSmall : List T.Directive → Bool)
    (layoutOf : (prog : List T.Directive) → progSmall prog = true → T.mach.Host)
    (prog_layoutOf : ∀ (prog : List T.Directive) (h : progSmall prog = true),
      T.mach.prog (layoutOf prog h) = prog) : TargetLayout T :=
  ⟨progSmall, layoutOf, prog_layoutOf, fun _ => false, fun _ h => nomatch h⟩

structure Compiled (T : Target) (lt : LegalTarget) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (fs : List Fn) (hints : List T.toIsa.Hints)
    (maxBound : Nat := 2048) where
  code : List T.Directive
  bounds : List (Sym × Nat)
  compileModule_eq :
    compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints = .ok (code, bounds)
  compile_eq : compileWith T.toIsa lt fs hints = .ok code
  bound_mem : ∀ {nm : Sym}, nm ∈ fs.map Fn.name → (nm, (lookupFnBound bounds nm).getD 0) ∈ bounds
  bound_le : ∀ (nm : Sym), (lookupFnBound bounds nm).getD 0 ≤ maxBound
  host : T.mach.Host
  prog_host : T.mach.prog host = code ++ exits.map T.frame.label
  labelsUnique : T.LabelsUnique host

namespace Compiled

variable {T : Target} {lt : LegalTarget} {extCallees : List (SigEntry × Nat)}
  {exits : List Sym} {nX : Nat} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}

@[expose] def bound (M : Compiled T lt extCallees exits nX fs hints maxBound) (nm : Sym) : Nat :=
  (lookupFnBound M.bounds nm).getD 0

theorem bound_mem_of_mem (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {nm : Sym} (hnm : nm ∈ fs.map Fn.name) : (nm, M.bound nm) ∈ M.bounds := M.bound_mem hnm

theorem bound_le_max (M : Compiled T lt extCallees exits nX fs hints maxBound) (nm : Sym) :
    M.bound nm ≤ maxBound := M.bound_le nm

theorem code_infix_host (M : Compiled T lt extCallees exits nX fs hints maxBound) :
    M.code.IsInfixAt (T.mach.prog M.host) 0 := by
  rw [M.prog_host]; exact ⟨exits.map T.frame.label, rfl⟩

theorem defined_exit_host (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {g : Sym} (hg : g ∈ exits) : T.Defined M.host g := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  refine ⟨M.code.length + i, ?_⟩
  rw [M.prog_host, List.getElem?_append_right (by omega), List.getElem?_map]; simp [hi]

theorem fnSpec [PostPairOk T] (M : Compiled T lt extCallees exits nX fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec h p.1.1 (legalEnv lt (Env.ofModule mod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ mod.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined h g) {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined h f.name ∧ T.FnSpec h f.name
      (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (M.bound f.name) nX := by
  obtain ⟨f', hf', hnm, hdef, hspec⟩ :=
    compile_sound T h lt mod Γ extCallees exits nX hints M.code M.bounds k₀
      (hfs ▸ M.compileModule_eq) hc hu hacyc hwf hsupp hwp hext hext_uniq hexits
      (f.name, M.bound f.name) (M.bound_mem (hfs ▸ List.mem_map_of_mem hf))
  have hMnd : (mod.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp (mod.namesNodup_of_checkNamesNodup
      ((Bool.and_eq_true _ _).mp hacyc).1)).1
  have hfeq := fn_eq_of_mem_fns hMnd hf hf' hnm; subst hfeq; exact ⟨hdef, hspec⟩

theorem fnSpec_host [PostPairOk T] (M : Compiled T lt [] exits nX fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) :
    T.Defined M.host f.name ∧ T.FnSpec M.host f.name
      (legalEnv lt (Env.ofModule mod Γ) f.name (lt.legalSig f.as) (lt.legalSig f.rs))
      (M.bound f.name) nX :=
  M.fnSpec mod hfs M.host Γ 0 M.code_infix_host M.labelsUnique hacyc hwf hsupp hwp
    (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ hg => M.defined_exit_host hg) hf

theorem fnSpec_host_src [PostPairOk T] (M : Compiled T lt [] exits nX fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (Γ : Env)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) (has : lt.legalSig f.as = f.as) (hbs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined M.host f.name ∧ T.FnSpec M.host f.name (Γ f.name f.as f.rs) (M.bound f.name) nX := by
  obtain ⟨hdef, hspec⟩ := M.fnSpec_host mod hfs Γ hacyc hwf hsupp hwp hf
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hbs
    (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec⟩

theorem fnSpec_noExit_id [PostPairOk T] (M : Compiled T lt [] [] nX fs hints maxBound)
    (mod : Module) (hfs : mod.fns = fs) (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : M.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hacyc : mod.checkAcyclic = true) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hsupp : ∀ f ∈ mod.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hwp : ∀ f ∈ mod.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined h f.name ∧ T.FnSpec h f.name (Γ f.name f.as f.rs) (M.bound f.name) nX := by
  obtain ⟨hdef, hspec⟩ := M.fnSpec mod hfs h Γ k₀ hc hu hacyc hwf hsupp hwp
    (fun _ h => nomatch h) ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    (fun _ h => nomatch h) hf
  exact ⟨hdef, fnSpec_of_legalEnv_legalSig_eq_noExit has hrs
    (List.mem_append_left _ (List.mem_map_of_mem hf)) hnoex hspec⟩

theorem compileModule_supportsSource {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModule I lt raBytes extCallees exits nX fs hints = .ok (code, bounds) →
      ∀ f ∈ fs, (f.earlyOpt).body.supportsSource lt = true
  | _, [], [], _, _, _, _, hf => nomatch hf
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by
    dsimp only [compileModule] at h; cases h
  | _, f :: fs, _ :: _, _, _, h, g, hg => by
    have hsupp := compileModule_cons_supportsSource h
    rw [compileModule_cons_mid hsupp] at h; dsimp only at h
    split at h <;> try (simp at h; done)
    split at h <;> try (simp at h; done)
    rename_i hrest
    exact (List.mem_cons.mp hg).elim (· ▸ hsupp) (compileModule_supportsSource hrest g)

theorem supportsSource (M : Compiled T lt extCallees exits nX fs hints maxBound) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSource lt = true :=
  compileModule_supportsSource M.compileModule_eq

end Compiled

theorem supportsAll_to_forall {lt : LegalTarget} {fs : List Fn}
    (h : fs.all (fun f => (f.earlyOpt).body.supportsSource lt) = true) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSource lt = true :=
  fun f hf => List.all_eq_true.mp h f hf

@[expose] def checkCompile (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) : Bool :=
  checkCompileResult T.frame.label L.progSmall
    (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints)
    (fs.map Fn.name) exits maxBound

@[expose] def compileChecked (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (hcl : Rega.LabelClean T.toIsa) (extCallees : List (SigEntry × Nat)) (exits : List Sym)
    (nX : Nat) (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (h : checkCompile T L lt extCallees exits nX fs hints maxBound = true) :
    Compiled T lt extCallees exits nX fs hints maxBound where
  code := extractCode (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints)
  bounds := extractBounds (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints)
  compileModule_eq := (checkCompileResult_parts h).1
  compile_eq := compileWith_of_compileModule (checkCompileResult_parts h).1
  bound_mem := fun hnm =>
    bound_mem_of_all (checkCompileResult_parts h).1 (checkCompileResult_parts h).2.2.2.2.2.2 hnm
  bound_le :=
    bound_le_of_all (checkCompileResult_parts h).1 (checkCompileResult_parts h).2.2.2.2.2.1
  host := L.layoutOf
    (extractCode (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints) ++
      exits.map T.frame.label)
    (checkCompileResult_parts h).2.2.2.2.1
  prog_host := L.prog_layoutOf _ _
  labelsUnique := by
    have hp := checkCompileResult_parts h
    intro i j l hi hj; rw [L.prog_layoutOf _ hp.2.2.2.2.1] at hi hj
    exact compileModule_labelsUnique hcl hp.1 hp.2.2.2.1
      (by simp only [List.all_append, Bool.and_eq_true]; exact ⟨hp.2.1, hp.2.2.1⟩) i j l hi hj

@[expose] def checkCompileWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048) : Bool :=
  checkCompileResultWithLabels T.frame.label L.labelsNodup L.progSmall
    (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints)
    (fs.map Fn.name) exits maxBound

@[expose] def compileCheckedWithLabels (T : Target) (L : TargetLayout T) (lt : LegalTarget)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (fs : List Fn) (hints : List T.toIsa.Hints) (maxBound : Nat := 2048)
    (h : checkCompileWithLabels T L lt extCallees exits nX fs hints maxBound = true) :
    Compiled T lt extCallees exits nX fs hints maxBound where
  code := extractCode (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints)
  bounds := extractBounds (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints)
  compileModule_eq := (checkWithLabels_parts h).1
  compile_eq := compileWith_of_compileModule (checkWithLabels_parts h).1
  bound_mem := fun hnm =>
    bound_mem_of_all (checkWithLabels_parts h).1 (checkWithLabels_parts h).2.2.2.2 hnm
  bound_le := bound_le_of_all (checkWithLabels_parts h).1 (checkWithLabels_parts h).2.2.2.1
  host := L.layoutOf
    (extractCode (compileModule T.toIsa lt T.frame.raBytes extCallees exits nX fs hints) ++
      exits.map T.frame.label)
    (checkWithLabels_parts h).2.2.1
  prog_host := L.prog_layoutOf _ _
  labelsUnique :=
    L.labelsUnique_layoutOf (checkWithLabels_parts h).2.2.1 (checkWithLabels_parts h).2.1

/-! ## Stack zeros and concrete execution harness (`TargetInit`) -/

def stackZeros (n : Nat) : List UInt8 := List.replicate n 0
theorem stackZeros_length (n : Nat) : (stackZeros n).length = n := List.length_replicate
attribute [irreducible] stackZeros

theorem sep_replace_eq {P Q R : Mem 64 → Prop} {m₀ m : Mem 64}
    (hP : P m₀) (hm : m =⋆ (Eq m₀ ⋆ Q) ⋆ R) : (m =⋆ (P ⋆ Q) ⋆ R) :=
  sep_mono (fun _ => sep_mono (fun _ e => e ▸ hP)) hm

structure TargetInit (T : Target) (maxStack : Nat := 2048) (maxMem : Nat := 8192) where
  sp0 : BitVec 64
  ra0 : T.mach.Addr
  ret0 : T.Reg
  arg0 : T.Reg
  initState : Nat → List UInt8 → {as : List Ty} → Tup Val as → T.mach.MData
  get_sp : ∀ n bs {as : List Ty} (args : Tup Val as),
    T.mach.getGpr (initState n bs args) T.frame.sp = sp0
  argsIn : ∀ n bs {as : List Ty} (args : Tup Val as),
    (T.toIsa.assignArgs as).isSome = true → T.ArgsIn args (initState n bs args)
  raReg : ∀ n bs {as : List Ty} (args : Tup Val as), T.frameSpec.raReg (initState n bs args) ra0
  spEntry : T.frameSpec.spEntry sp0
  mem_entry : ∀ n bs {as : List Ty} (args : Tup Val as), n ≤ maxStack → bs.length ≤ maxMem →
    (T.mach.mem (initState n bs args) =⋆
      Eq (bs.At 0x1000#64) ⋆ T.Entry sp0 ra0 n ⋆ Std.ExtHashMap.emp)
  retsIn_singleton : ∀ (v : Val i64) (s : T.mach.MData),
    T.RetsIn (bs := [i64]) (v, ()) s → T.mach.getGpr s ret0 = v
  argsIn_singleton : ∀ (v : Val i64) (s : T.mach.MData),
    T.ArgsIn (as := [i64]) (v, ()) s → T.mach.getGpr s arg0 = v

section TargetInitHelpers

variable {T : Target} {maxStack maxMem : Nat} (I : TargetInit T maxStack maxMem)

theorem TargetInit.run_fnSpec_of (host : T.mach.Host) (bound : Sym → Nat) (maxBound : Nat)
    (hbound_le : ∀ nm, bound nm ≤ maxBound) {nm : Sym} {as bs : List Ty} {spec : Spec as bs}
    {nX : Nat} (hf : T.FnSpec host nm spec (bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post bs} {X : XPost} (hspec : spec args (bsMem.At 0x1000#64) Q X)
    {post : T.mach.State → Prop}
    (hpost : ∀ st,
      (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (bound nm) ⋆ Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step host) post
      (T.mach.mkState (I.initState (bound nm) bsMem args) (T.mach.labelAddr host nm)) := by
  have hmem := I.mem_entry (bound nm) bsMem args (Nat.le_trans (hbound_le nm) hbound) hbs
  rw [← I.get_sp (bound nm) bsMem args] at hmem
  refine eventually_weaken _ _ _ _ ?_ (hf args (bsMem.At 0x1000#64) Q X hspec
    (I.initState (bound nm) bsMem args) I.ra0 Std.ExtHashMap.emp (I.argsIn _ _ _ hargs)
    (I.raReg _ _ _) (by rw [I.get_sp]; exact I.spEntry) hmem)
  rintro st (⟨hpc, rets, m', hQ, hrets, _, hm'⟩ | ⟨sym', cs, xs, m', hX, _, hpc, has, _⟩)
  · rw [I.get_sp] at hm'; exact hpost st (Or.inl ⟨hpc, rets, m', hQ, hrets, hm'⟩)
  · exact hpost st (Or.inr ⟨sym', cs, xs, m', hX, hpc, has⟩)

theorem TargetInit.run_ret1_sep_of (host : T.mach.Host) (bound : Sym → Nat) (maxBound : Nat)
    (hbound_le : ∀ nm, bound nm ≤ maxBound) {nm : Sym} {as : List Ty} {t : Ty}
    {spec : Spec as [t]} {nX : Nat} (hf : T.FnSpec host nm spec (bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (v : Val t) (P : Mem 64 → Prop)
    (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [t]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (bound nm) ⋆ Std.ExtHashMap.emp))
      (T.mach.mkState (I.initState (bound nm) bsMem args) (T.mach.labelAddr host nm)) := by
  refine I.run_fnSpec_of host bound maxBound hbound_le hf bsMem args hbs hargs hspec ?_ hbound
  rintro st (⟨hpc, rets, m', hq, hrets, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · obtain ⟨rfl, hP⟩ := hQ rets m' hq; exact ⟨hpc, hrets, sep_replace_eq hP hm'⟩
  · exact hx.elim

theorem TargetInit.run_ret1_of (host : T.mach.Host) (bound : Sym → Nat) (maxBound : Nat)
    (hbound_le : ∀ nm, bound nm ≤ maxBound) {nm : Sym} {as : List Ty} {t : Ty}
    {spec : Spec as [t]} {nX : Nat} (hf : T.FnSpec host nm spec (bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (v : Val t) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post [t]}
    (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st))
      (T.mach.mkState (I.initState (bound nm) bsMem args) (T.mach.labelAddr host nm)) :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1⟩)
    (I.run_ret1_sep_of host bound maxBound hbound_le hf bsMem args v (fun _ => True) hbs hargs
      hspec (fun r m' hm => ⟨hQ r m' hm, trivial⟩) hbound)

theorem TargetInit.run_ret1_i64_of (host : T.mach.Host) (bound : Sym → Nat) (maxBound : Nat)
    (hbound_le : ∀ nm, bound nm ≤ maxBound) {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    {nX : Nat} (hf : T.FnSpec host nm spec (bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (bound nm) bsMem args) (T.mach.labelAddr host nm)) :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, I.retsIn_singleton v _ h.2⟩)
    (I.run_ret1_of host bound maxBound hbound_le hf bsMem args v hbs hargs hspec hQ hbound)

theorem TargetInit.run_ret1_sep_i64_of (host : T.mach.Host) (bound : Sym → Nat) (maxBound : Nat)
    (hbound_le : ∀ nm, bound nm ≤ maxBound) {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    {nX : Nat} (hf : T.FnSpec host nm spec (bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (P : Mem 64 → Prop) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post [i64]}
    (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (bound nm) ⋆ Std.ExtHashMap.emp))
      (T.mach.mkState (I.initState (bound nm) bsMem args) (T.mach.labelAddr host nm)) :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, I.retsIn_singleton v _ h.2.1, h.2.2⟩)
    (I.run_ret1_sep_of host bound maxBound hbound_le hf bsMem args v P hbs hargs hspec hQ hbound)

section CompiledInit
variable {lt : LegalTarget} {extCallees : List (SigEntry × Nat)} {exits : List Sym}
  {nX : Nat} {fs : List Fn} {hints : List T.toIsa.Hints} {maxBound : Nat}

theorem TargetInit.run_fnSpec (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {nm : Sym} {as bs : List Ty} {spec : Spec as bs} (hf : T.FnSpec M.host nm spec (M.bound nm) nX)
    (bsMem : List UInt8) (args : Tup Val as) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post bs} {X : XPost}
    (hspec : spec args (bsMem.At 0x1000#64) Q X) {post : T.mach.State → Prop}
    (hpost : ∀ st, (T.mach.pc st = I.ra0 ∧ ∃ rets m', Q rets m' ∧ T.RetsIn rets (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ Eq m' ⋆ T.Exit I.sp0 (M.bound nm) ⋆ Std.ExtHashMap.emp)) ∨
      (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64), X sym' cs xs m' ∧
        T.mach.pc st = T.mach.labelAddr M.host sym' ∧ T.ArgsIn xs (T.mach.data st)) → post st)
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host) post
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_fnSpec_of M.host M.bound maxBound M.bound_le_max hf bsMem args hbs hargs hspec hpost hbound

theorem TargetInit.run_ret1 (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [t]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()))
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st))
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_of M.host M.bound maxBound M.bound_le_max hf bsMem args v hbs hargs hspec hQ hbound

theorem TargetInit.run_ret1_i64 (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (hbs : bsMem.length ≤ maxMem) (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()))
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_i64_of M.host M.bound maxBound M.bound_le_max hf bsMem args v hbs hargs hspec hQ hbound

theorem TargetInit.run_ret1_sep (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {nm : Sym} {as : List Ty} {t : Ty} {spec : Spec as [t]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val t) (P : Mem 64 → Prop) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post [t]}
    (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.RetsIn (bs := [t]) (v, ()) (T.mach.data st) ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (M.bound nm) ⋆ Std.ExtHashMap.emp))
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_sep_of M.host M.bound maxBound M.bound_le_max hf bsMem args v P hbs hargs hspec hQ
    hbound

theorem TargetInit.run_ret1_sep_i64 (M : Compiled T lt extCallees exits nX fs hints maxBound)
    {nm : Sym} {as : List Ty} {spec : Spec as [i64]}
    (hf : T.FnSpec M.host nm spec (M.bound nm) nX) (bsMem : List UInt8) (args : Tup Val as)
    (v : Val i64) (P : Mem 64 → Prop) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true) {Q : Post [i64]}
    (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ()) ∧ P m')
    (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step M.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v ∧
        (T.mach.mem (T.mach.data st) =⋆ P ⋆ T.Exit I.sp0 (M.bound nm) ⋆ Std.ExtHashMap.emp))
      (T.mach.mkState (I.initState (M.bound nm) bsMem args) (T.mach.labelAddr M.host nm)) :=
  I.run_ret1_sep_i64_of M.host M.bound maxBound M.bound_le_max hf bsMem args v P hbs hargs hspec
    hQ hbound

end CompiledInit
end TargetInitHelpers

/-! ## Table-Aware (`*Tables`) Soundness (`IC-4a`) -/

theorem emitTables_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (htcl : EmitTableClean T.toIsa) :
    ∀ {tables : List CallTable}, (tables.map CallTable.name).Nodup →
      (∀ (i : Nat) (l : Sym), (emitTables T.toIsa tables)[i]? = some (T.frame.label l) →
        l ∈ tables.map CallTable.name) ∧
      (∀ (i j : Nat) (l : Sym), (emitTables T.toIsa tables)[i]? = some (T.frame.label l) →
        (emitTables T.toIsa tables)[j]? = some (T.frame.label l) → i = j)
  | [], _ => ⟨fun _ _ hi => by simp [emitTables] at hi, fun _ _ _ hi => by simp [emitTables] at hi⟩
  | tbl :: tbls, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp only [emitTables]; rw [List.flatMap_cons]
    obtain ⟨ih_mem, ih_uniq⟩ := emitTables_code_labels hcl htcl hnd.2
    obtain ⟨body, hbody, hnolab⟩ := htcl tbl
    have h1 : ∀ (i : Nat) (l : Sym),
        (T.frame.emitTable tbl)[i]? = some (T.frame.label l) → i = 0 ∧ l = tbl.name := by
      intro i l hi; rw [hbody] at hi
      cases i with
      | zero => simp at hi; exact ⟨rfl, (hcl.label_inj tbl.name l hi).symm⟩
      | succ _ => simp at hi; exact absurd (List.mem_of_getElem? hi) (hnolab l)
    refine ⟨fun i l hi => (append_label_mem T.frame.label (fun i l h => (h1 i l h).2) ih_mem i l
      hi).elim (· ▸ List.mem_cons_self) (List.mem_cons_of_mem _),
      append_label_unique T.frame.label (fun i j l hi hj => by rw [(h1 i l hi).1, (h1 j l hj).1])
        ih_uniq fun i j l hi hj => hnd.1 ((h1 i l hi).2 ▸ ih_mem j l hj)⟩

theorem append_tables_exits_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (htcl : EmitTableClean T.toIsa) {fs : List Fn} {tables : List CallTable} {exits : List Sym}
    {fnCode : List T.Directive}
    (hfn_mem : ∀ (i : Nat) (l : Sym), fnCode[i]? = some (T.frame.label l) →
      ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a)
    (hfn_uniq : ∀ (i j : Nat) (l : Sym), fnCode[i]? = some (T.frame.label l) →
      fnCode[j]? = some (T.frame.label l) → i = j)
    (hnd : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      ((fnCode ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)[i]? =
        some (T.frame.label l) →
      ((fnCode ++ emitTables T.toIsa tables) ++ exits.map T.frame.label)[j]? =
        some (T.frame.label l) → i = j := by
  have hnd1 := List.nodup_append.mp hnd; have hnd2 := List.nodup_append.mp hnd1.1
  simp only [List.all_append, Bool.and_eq_true] at hok
  obtain ⟨ht_mem, ht_uniq⟩ := emitTables_code_labels (T := T) hcl htcl hnd2.2.1
  have hmid_mem := append_label_mem T.frame.label hfn_mem ht_mem
  have hmid_uniq := append_label_unique T.frame.label hfn_uniq ht_uniq fun i₁ k₂ l hi₁ hk₂ => by
    have hmt := ht_mem k₂ l hk₂; obtain ⟨f, hf, rfl | ⟨_, hl_eq⟩⟩ := hfn_mem i₁ l hi₁
    · exact hnd2.2.2 f.name (List.mem_map_of_mem hf) f.name hmt rfl
    · exact lname_ne_cross (List.all_eq_true.mp hok.1.2 l hmt) hl_eq.symm
  refine append_label_unique T.frame.label hmid_uniq
    (fun i j l hi hj => nodup_getElem?_inj hnd1.2.1 (exits_label_getElem? hcl hi)
      (exits_label_getElem? hcl hj))
    fun i₁ k₂ l hi₁ hk₂ => ?_
  have hmemE := List.mem_of_getElem? (exits_label_getElem? hcl hk₂)
  rcases hmid_mem i₁ l hi₁ with ⟨f, hf, rfl | ⟨_, hl_eq⟩⟩ | hmt
  · exact hnd1.2.2 f.name (List.mem_append_left _ (List.mem_map_of_mem hf)) f.name hmemE rfl
  · exact lname_ne_cross (List.all_eq_true.mp hok.2 l hmemE) hl_eq.symm
  · exact hnd1.2.2 l (List.mem_append_right _ hmt) l hmemE rfl

theorem checkTablesIn_sub {used allowed : List CallTable}
    (h : checkTablesIn used allowed = true) : ∀ t ∈ used, t ∈ allowed := fun t ht => by
  obtain ⟨t', ht', heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp h t ht)
  rwa [CallTable.beq_iff_eq.mp heq]

theorem checkTablesIn_mono {used t₁ t₂ : List CallTable}
    (hsub : ∀ t ∈ t₁, t ∈ t₂) (h : checkTablesIn used t₁ = true) :
    checkTablesIn used t₂ = true := by
  dsimp only [checkTablesIn]; rw [List.all_eq_true]
  exact fun t ht =>
    List.any_eq_true.mpr ⟨t, hsub t (checkTablesIn_sub h t ht), CallTable.beq_iff_eq.mpr rfl⟩

theorem compileModuleTablesAux_supportsSourceTables {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleTablesAux I lt raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) → ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true
  | _, [], [], _, _, _, _, hf => nomatch hf
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by
    dsimp only [compileModuleTablesAux] at h; cases h
  | _, f :: fs, hint :: _, _, _, h, g, hg => by
    dsimp only [compileModuleTablesAux] at h
    cases hs : (f.earlyOpt).body.supportsSourceTables lt
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hs, ↓reduceIte] at h
      cases ht : checkTablesIn (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables
          tables
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ht, ↓reduceIte] at h
        split at h <;> try (simp at h; done)
        split at h <;> try (simp at h; done)
        rename_i hrest
        exact (List.mem_cons.mp hg).elim (· ▸ hs)
          (compileModuleTablesAux_supportsSourceTables hrest g)

theorem compileModuleTables_supportsSourceTables {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (h : compileModuleTables I lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)) :
    ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true := by
  dsimp only [compileModuleTables] at h
  split at h; · rename_i haux; exact compileModuleTablesAux_supportsSourceTables haux
  · cases h

theorem fn_midTables_wf {lt : LegalTarget} {f : Fn} (_hwf : f.Wf) : (f.midTables lt).Wf := by
  dsimp only [Fn.midTables, Fn.midFromEarlyTables, Fn.Wf]
  rw [Fn.midStageTables_eq]; exact Func.renorm_wf _

theorem fn_midTables_spec {lt : LegalTarget} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost} {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (f.midTables lt).body xs' m Q' X' := by
  subst hxs
  have hwf₁ : (f.earlyOpt).body.Wf := Func.earlyOpt_wf hwf
  have hopt : Func.spec Γ (f.earlyOpt).body xs m P E := Func.earlyOpt_spec hwf hs
  have hmono := Func.spec_mono (legalEnv lt Γ) (Func.legalTables lt (f.earlyOpt).body)
    (encodeTup lt f.as xs) m (legalPost lt P) Q' (legalXPost lt E) X' hQ hX
    (Func.legal_tables_spec lt (f.earlyOpt).body hwf₁ hsupp Γ xs m P E hopt)
  have hs4 := latePipeline_spec lt (Func.legalTables lt (f.earlyOpt).body)
    (Func.legal_tables_wf lt hwf₁) hmono
  have h5 := Func.renorm_spec (Func.lateCondThread_wf (Func.renorm_wf _))
    (Func.lateCondThread_spec (Func.renorm_wf _) hs4)
  dsimp only [Fn.midTables, Fn.midFromEarlyTables]
  exact (congrArg (fun b => Func.spec (legalEnv lt Γ) b (encodeTup lt f.as xs) m Q' X')
    (Fn.midStageTables_eq lt f.earlyOpt)).mpr h5

theorem fn_midWithTables_sig (lt : LegalTarget) (cd : List Nat) (f : Fn) :
    (Fn.midWithTables lt cd f).sig = (f.midTables lt).sig := rfl

theorem fn_midWithTables_wf {lt : LegalTarget} {cd : List Nat} {f : Fn} (hwf : f.Wf) :
    (Fn.midWithTables lt cd f).Wf := by
  dsimp only [Fn.midWithTables, Fn.midFromEarlyWithTables, Fn.Wf]
  by_cases hcd : cd.isEmpty
  · simp only [hcd, ↓reduceIte]; exact fn_midTables_wf hwf
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact fn_midTables_wf hwf
    | some p =>
      rcases p with ⟨_, _, _⟩; dsimp only; rw [Fn.midStageWithTables_eq]; exact Func.renorm_wf _

theorem fn_midWithTables_spec {lt : LegalTarget} {cd : List Nat} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost} {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (Fn.midWithTables lt cd f).body xs' m Q' X' := by
  dsimp only [Fn.midWithTables, Fn.midFromEarlyWithTables, Fn.earlyOpt]
  by_cases hcd : cd.isEmpty
  · simp only [hcd, ↓reduceIte]; exact fn_midTables_spec hwf hsupp Γ hxs hQ hX hs
  · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
    cases CondThreadOpt.decodeCrossPlans cd with
    | none => exact fn_midTables_spec hwf hsupp Γ hxs hQ hX hs
    | some p =>
      rcases p with ⟨p1, p2, p34?⟩; subst hxs
      have hwf₁ : (Func.earlyOpt f.body).Wf := Func.earlyOpt_wf hwf
      have hopt : Func.spec Γ (Func.earlyOpt f.body) xs m P E := Func.earlyOpt_spec hwf hs
      have hmono := Func.spec_mono (legalEnv lt Γ) (Func.legalTables lt (Func.earlyOpt f.body))
        (encodeTup lt f.as xs) m (legalPost lt P) Q' (legalXPost lt E) X' hQ hX
        (Func.legal_tables_spec lt (Func.earlyOpt f.body) hwf₁ hsupp Γ xs m P E hopt)
      have hs4 := latePipeline_spec lt (Func.legalTables lt (Func.earlyOpt f.body))
        (Func.legal_tables_wf lt hwf₁) hmono
      have h5 := Func.renorm_spec
        (Func.lateCondThreadWith_wf (some (p1, p2)) p34? (Func.renorm_wf _))
        (Func.lateCondThreadWith_spec (some (p1, p2)) p34? (Func.renorm_wf _) hs4)
      dsimp only; rw [Fn.midStageWithTables_eq]; exact h5

private theorem compileFnWithTables_correct_iso (T : Target) [PostPairOkTables T]
    (host : T.mach.Host) (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (fnTables : List CallTable) (f : Fn) (Γ_src : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (Fn.midWithTables lt hints.crossData f) fnTables = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E fnTables ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hiso : ∀ as bs xs m P E', Γ_src f.name as bs xs m P E' → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E', Γ_src f.name f.as f.rs xs m P E' → Func.spec Γ_src f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γ_src g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E fnTables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host fnTables) :
    T.FnSpec host f.name
      (legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX :=
  fnSpec_of_spec (midBody_iso_spec (fn_midWithTables_spec hwf hsupp Γ_src) hiso hsound)
    (PostPairOkTables.lowerFn_tables_correct host hints E fnTables
      (Fn.midWithTables lt hints.crossData f) (legalEnv lt Γ_src) n nX bound
      (fn_midWithTables_wf hwf) hl hc hu hfr hn hcal hex htables)

theorem compileTablesAux_sound_aux (T : Target) [PostPairOkTables T] (host : T.mach.Host)
    (lt : LegalTarget) (M : Module) (Γ : Env) (hnd : M.namesNodup)
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (hexits : ∀ g ∈ exits, T.Defined host g) (htables : T.TablesOk host tables) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModuleTablesAux T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host → (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, f ∈ M.fns ∧ f.Wf ∧ (f.earlyOpt).body.supportsSourceTables lt = true ∧
        ∀ xs m P E, Env.ofModule M Γ f.name f.as f.rs xs m P E →
          Func.wp (Env.ofModule M Γ) f.body xs m P E) →
      (∀ p ∈ extCallees,
        T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpec host p.1
          (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModuleTablesAux] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModuleTablesAux] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfM, hfwf, hfsupp, hfwp⟩ := hfns f List.mem_cons_self
    dsimp only [compileModuleTablesAux] at hcm; simp only [hfsupp, ↓reduceIte] at hcm
    cases htin : checkTablesIn
        (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables tables
    · simp only [htin, Bool.false_eq_true, ↓reduceIte] at hcm; cases hcm
    · simp only [htin, ↓reduceIte] at hcm
      cases hl : Rega.lowerFn T.toIsa hint
          (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).ext
          (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt)
          (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables with
      | error _ => simp [hl] at hcm
      | ok c =>
        cases hchk : checkAndBoundExtTables T.toIsa T.frame.raBytes exits nX extCallees hint
            (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).ext
            (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables with
        | none => simp [hl, hchk] at hcm
        | some b =>
          simp only [hl, hchk] at hcm
          cases hrest : compileModuleTablesAux T.toIsa lt T.frame.raBytes
              (((Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).sig, b) :: extCallees)
              exits nX tables fs hints with
          | error _ => simp [hrest] at hcm
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
            obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
            obtain ⟨hfr, hn, hcal_b, hex_b⟩ := checkAndBoundExtTables_spec hchk
            exact acyc_step_sound f (Fn.midWithTables lt hint.crossData f) rfl hfsnd'.1 hexits
              hcal_b hex_b hext hext_eq hext_disj
              (defined_of_lowerFn_tables_postPair
                (f := Fn.midWithTables lt hint.crossData f) hl hc_inf) rfl
              (fun bound hcal hex => compileFnWithTables_correct_iso T host lt hint
                (Fn.midWithTables lt hint.crossData f).ext
                (Fn.midWithTables lt hint.crossData f).tables f (Env.ofModule M Γ) b nX bound
                hfwf hfsupp hl hc_inf hu hfr hn (ofModule_sig_iso hnd hfM Γ) hfwp hcal hex
                (htables.mono (checkTablesIn_sub htin)))
              (fun he' hq' hd' => compileTablesAux_sound_aux T host lt M Γ hnd exits nX tables
                hexits htables hrest hcs_inf hu hfsnd'.2
                (fun g hg => hfns g (List.mem_cons_of_mem f hg)) he' hq' hd') p hp

theorem compileTables_sound (T : Target) [PostPairOkTables T] (host : T.mach.Host)
    (lt : LegalTarget) (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (hints : List T.toIsa.Hints) (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleTables T.toIsa lt T.frame.raBytes extCallees exits nX tables M.fns hints =
      .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpec host p.1.1 (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host tables) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpec host p.1
        (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX := by
  dsimp only [compileModuleTables] at hcm
  split at hcm
  · rename_i fnCode bs haux
    simp only [Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
    have hMod := (Module.moduleOk_of_checkAcyclic hacyc hwf hwp).ofModule
    exact compileTablesAux_sound_aux T host lt M Γ hMod.nodup exits nX tables hexits htables
      haux (List.IsInfixAt.append hc).1 hu (List.nodup_append.mp hMod.nodup).1
      (fun f hf => let ⟨pre, post, hs⟩ := List.mem_iff_append.mp hf
        ⟨hf, hwf f hf, hsupp f hf, (hMod.fnsOk pre f post hs).2.2⟩)
      hext hext_uniq.1 hext_uniq.2
  · cases hcm

/-! ## Stack-Argument + CallTable (`compileModuleTablesStack`) Soundness (`IC-5`) -/

theorem fnSpecRoStack_of_spec {T : Target} {h : T.mach.Host} {ro : RoState} {sym : Sym}
    {as bs : List Ty} {spec₁ spec₂ : Spec as bs} {n nX : Nat}
    (him : ∀ args m Q X, spec₂ args m Q X → spec₁ args m Q X)
    (hf : T.FnSpecRoStack h ro sym spec₁ n nX) : T.FnSpecRoStack h ro sym spec₂ n nX :=
  fun args m Q X hs => hf args m Q X (him args m Q X hs)

theorem fnSpecRoStack_of_empty_ro {T : Target} {h : T.mach.Host} {ro : RoState} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat}
    (hf : T.FnSpecRoStack h RoState.empty sym spec n nX) : T.FnSpecRoStack h ro sym spec n nX := by
  intro args m Q X hspec locs s ra R hargs hra hsp hmem
  have hmem0 : T.mach.mem s =⋆ Eq m ⋆
      T.EntryStack (T.mach.getGpr s T.frame.sp) ra n locs args ⋆
      (Eq RoState.empty.mem ⋆ (Eq ro.mem ⋆ R)) := by
    rw [show RoState.empty.mem = ∅ from rfl, eq_empty_eq_emp, emp_sep]; exact hmem
  have hev := hf args m Q X hspec locs s ra (Eq ro.mem ⋆ R) hargs hra hsp hmem0
  simpa only [show RoState.empty.mem = ∅ from rfl, eq_empty_eq_emp, emp_sep] using hev

theorem fnSpecRoStack_of_legalEnv_legalSig_eq_noExit {T : Target} {host : T.mach.Host}
    {ro : RoState} {lt : LegalTarget} {M : Module} {Γ : Env} {sym : Sym}
    {as bs : List Ty} {n nX : Nat}
    (has : lt.legalSig as = as) (hbs : lt.legalSig bs = bs)
    (hmem : (sym, as, bs) ∈ M.sigs)
    (hnoex : ∀ args m Q X X', Γ sym as bs args m Q X → Γ sym as bs args m Q X')
    (hf : T.FnSpecRoStack host ro sym
      (legalEnv lt (Env.ofModule M Γ) sym (lt.legalSig as) (lt.legalSig bs)) n nX) :
    T.FnSpecRoStack host ro sym (Γ sym as bs) n nX := by
  intro args m Q X hΓ locs s ra R hargs hra hspE hmemS
  let args' : Tup Val (lt.legalSig as) := cast (congrArg (Tup Val) has.symm) args
  let Q' : Post (lt.legalSig bs) := fun r m₁ => Q (cast (congrArg (Tup Val) hbs) r) m₁
  have hleg : legalEnv lt (Env.ofModule M Γ) sym (lt.legalSig as) (lt.legalSig bs)
      args' m Q' (fun _ _ _ _ => False) := by
    refine ⟨as, bs, rfl, rfl, args, Q, (fun _ _ _ _ => False), ?_, ?_, ?_,
      ⟨hmem, hnoex args m Q X (fun _ _ _ _ => False) hΓ⟩⟩
    · rw [cast_eq]; exact encodeTup_eq_cast_of_legalSig_eq has args
    · rintro r m₁ ⟨xs, rfl, hq⟩
      dsimp only [Q']; rw [cast_eq, encodeTup_eq_cast_of_legalSig_eq hbs xs, cast_cast_eq]; exact hq
    · rintro _ _ _ _ ⟨_, _, _, _, hx⟩; exact hx.elim
  have hEq : ∀ {as₁ as₂ : List Ty} (he : as₁ = as₂) (a : Tup Val as₁)
      (ls : Tup (AbiLoc T.Reg T.VReg) as₁),
      let a' : Tup Val as₂ := cast (congrArg (Tup Val) he) a
      let ls' : Tup (AbiLoc T.Reg T.VReg) as₂ := cast (congrArg (Tup (AbiLoc T.Reg T.VReg)) he) ls
      (T.ArgsInStack a s ls ↔ T.ArgsInStack a' s ls') ∧
      T.EntryStack (T.mach.getGpr s T.frame.sp) ra n ls a =
        T.EntryStack (T.mach.getGpr s T.frame.sp) ra n ls' a' ∧
      T.toIsa.stackArgCount as₁ = T.toIsa.stackArgCount as₂ := by
    intro as₁ as₂ he a ls; subst he; exact ⟨Iff.rfl, rfl, rfl⟩
  let locs' : Tup (AbiLoc T.Reg T.VReg) (lt.legalSig as) :=
    cast (congrArg (Tup (AbiLoc T.Reg T.VReg)) has.symm) locs
  obtain ⟨hAIff, hEEq, hCEq⟩ := hEq has.symm args locs
  have hev := hf args' m Q' (fun _ _ _ _ => False) hleg locs' s ra R
    (hAIff.mp hargs) hra hspE (hEEq ▸ hmemS)
  refine eventually_weaken _ _ _ _ ?_ hev
  rintro st (⟨hpc, rets', m', hQ', hrets', hrest, hm'⟩ | ⟨_, _, _, _, hF, _⟩)
  · exact Or.inl ⟨hpc, cast (congrArg (Tup Val) hbs) rets', m', hQ',
      (T.retsIn_cast hbs rets' (T.mach.data st)).mpr hrets', hrest, by rwa [hCEq]⟩
  · exact hF.elim

theorem checkAndBoundExtStack_spec {I : Isa} {raBytes : Nat} {exits : List Sym} {nX : Nat}
    {bounds : List (SigEntry × Nat)} {h : I.Hints} {ext : Rega.Ext}
    {fnTables : List CallTable} {k_in n : Nat}
    (hc : checkAndBoundExtStack I raBytes exits nX bounds h ext fnTables k_in = some n) :
    Rega.effFrameStack I h ext fnTables k_in ≤ n ∧ n + raBytes + 8 * k_in ≤ 2 ^ 64 ∧
      (∀ g ∈ ext.callees, ∃ bg, lookupBound bounds g = some bg ∧
        Rega.effFrameStack I h ext fnTables k_in + raBytes + bg ≤ n) ∧
      (∀ g ∈ ext.exits, g ∈ exits ∧ nX ≤ n) := by
  dsimp only [checkAndBoundExtStack] at hc
  cases hcb :
      calleesBound (Rega.effFrameStack I h ext fnTables k_in) raBytes bounds ext.callees with
  | none => rw [hcb] at hc; cases hc
  | some n₁ =>
    rw [hcb] at hc
    cases hex : ext.exits.all (fun g => exits.contains g) with
    | false => rw [hex] at hc; cases hc
    | true =>
      rw [hex] at hc; simp only [↓reduceIte] at hc
      let n₁' := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      change (if Nat.ble (n₁' + raBytes + 8 * k_in) (2 ^ 64) = true then some n₁' else none) =
        some n at hc
      cases hble : Nat.ble (n₁' + raBytes + 8 * k_in) (2 ^ 64) with
      | false => rw [hble] at hc; cases hc
      | true =>
        rw [hble] at hc; simp only [↓reduceIte, Option.some.injEq] at hc; subst hc
        have hle_n : n₁ ≤ n₁' := by
          dsimp only [n₁']; cases ext.exits.isEmpty <;> simp [Nat.le_max_left]
        refine ⟨Nat.le_trans (calleesBound_ge hcb) hle_n, Nat.le_of_ble_eq_true hble,
          fun g hg => let ⟨bg, hbg, hbd⟩ := calleesBound_mem hcb g hg
            ⟨bg, hbg, Nat.le_trans hbd hle_n⟩,
          fun g hg => ⟨by simpa using List.all_eq_true.mp hex g hg, ?_⟩⟩
        have hne : ext.exits.isEmpty = false := by
          cases he : ext.exits with | nil => simp [he] at hg | cons _ _ => rfl
        dsimp only [n₁']; simp [hne, Nat.le_max_right]

private theorem defined_of_lowerFnStack {T : Target} {host : T.mach.Host}
    {hints : T.toIsa.Hints} {E : Rega.Ext} {f : Fn} {tables : List CallTable}
    {code : List T.Directive} {k₀ : Nat}
    (hl : Rega.lowerFnStack T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) : T.Defined host f.name := by
  have hhd := Rega.lowerFnStack_head_label hl
  cases code with
  | nil => cases hhd
  | cons d rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    exact ⟨k₀, (List.IsInfixAt.cons hc).1⟩

private theorem compileFnWithTablesStack_correct_iso (T : Target) (hfs : FrameStackOk T)
    (host : T.mach.Host) (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (fnTables : List CallTable) (f : Fn) (Γ_src : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyOpt).body.supportsSourceTables lt = true)
    (hl : Rega.lowerFnStack T.toIsa hints E (Fn.midWithTables lt hints.crossData f) fnTables =
      .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrameStack T.toIsa hints E fnTables
      (T.toIsa.stackArgCount (Fn.midWithTables lt hints.crossData f).as) ≤ n)
    (hn : n + T.frame.raBytes +
      8 * T.toIsa.stackArgCount (Fn.midWithTables lt hints.crossData f).as ≤ 2 ^ 64)
    (hiso : ∀ as bs xs m P E', Γ_src f.name as bs xs m P E' → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E', Γ_src f.name f.as f.rs xs m P E' → Func.spec Γ_src f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpecRoStack host RoState.empty g (legalEnv lt Γ_src g as bs) (bound g) nX ∧
      Rega.effFrameStack T.toIsa hints E fnTables
        (T.toIsa.stackArgCount (Fn.midWithTables lt hints.crossData f).as) +
        T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host fnTables) :
    T.FnSpecRoStack host RoState.empty f.name
      (legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX := by
  have hlow := Rega.lowerFnStack_tables_ro_correct T host hints E fnTables RoState.empty
    (Fn.midWithTables lt hints.crossData f) (legalEnv lt Γ_src) n nX bound hfs
    (fn_midWithTables_wf hwf) hl hc hu hfr hn hcal hex htables (T.RoAddrOk_empty host)
  have hspecEq : Func.specRo RoState.empty (legalEnv lt Γ_src)
      (Fn.midWithTables lt hints.crossData f).body =
      Func.spec (legalEnv lt Γ_src) (Fn.midWithTables lt hints.crossData f).body := by
    funext args m Q X
    exact propext (Func.wp_iff_wpRo_empty _ _ args m Q X).symm
  rw [hspecEq] at hlow
  exact fnSpecRoStack_of_spec
    (midBody_iso_spec (fn_midWithTables_spec hwf hsupp Γ_src) hiso hsound) hlow

private theorem compileTablesStackAux_sound_aux (T : Target) (hfs : FrameStackOk T)
    (host : T.mach.Host) (lt : LegalTarget) (M : Module) (Γ : Env) (hnd : M.namesNodup)
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (hexits : ∀ g ∈ exits, T.Defined host g) (htables : T.TablesOk host tables) :
    ∀ {fs : List Fn} {hints : List T.toIsa.Hints} {extCallees : List (SigEntry × Nat)}
      {code : List T.Directive} {bounds : List (Sym × Nat)} {k₀ : Nat},
      compileModuleTablesStackAux T.toIsa lt T.frame.raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) →
      code.IsInfixAt (T.mach.prog host) k₀ → T.LabelsUnique host → (fs.map Fn.name).Nodup →
      (∀ f ∈ fs, f ∈ M.fns ∧ f.Wf ∧ (f.earlyOpt).body.supportsSourceTables lt = true ∧
        ∀ xs m P E, Env.ofModule M Γ f.name f.as f.rs xs m P E →
          Func.wp (Env.ofModule M Γ) f.body xs m P E) →
      (∀ p ∈ extCallees,
        T.FnSpecRoStack host RoState.empty p.1.1
          (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX) →
      (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) →
      (∀ p ∈ extCallees, p.1.1 ∉ fs.map Fn.name) →
      ∀ p ∈ bounds, ∃ f ∈ fs, p.1 = f.name ∧ T.Defined host p.1 ∧
        T.FnSpecRoStack host RoState.empty p.1
          (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX
  | [], [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, hp => by
    dsimp only [compileModuleTablesStackAux] at hcm; cases hcm; cases hp
  | [], _ :: _, _, _, _, _, hcm, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, hcm, _, _, _, _, _, _, _, _, _ => by
    dsimp only [compileModuleTablesStackAux] at hcm; cases hcm
  | f :: fs, hint :: hints, extCallees, _, _, _, hcm, hc, hu, hfsnd, hfns,
      hext, hext_eq, hext_disj, p, hp => by
    have hfsnd' := List.nodup_cons.mp hfsnd
    obtain ⟨hfM, hfwf, hfsupp, hfwp⟩ := hfns f List.mem_cons_self
    dsimp only [compileModuleTablesStackAux] at hcm; simp only [hfsupp, ↓reduceIte] at hcm
    cases htin : checkTablesIn
        (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables tables
    · simp only [htin, Bool.false_eq_true, ↓reduceIte] at hcm; cases hcm
    · simp only [htin, ↓reduceIte] at hcm
      cases hl : Rega.lowerFnStack T.toIsa hint
          (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).ext
          (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt)
          (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables with
      | error _ => simp [hl] at hcm
      | ok c =>
        cases hchk : checkAndBoundExtStack T.toIsa T.frame.raBytes exits nX extCallees hint
            (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).ext
            (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).tables
            (T.toIsa.stackArgCount
              (Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).as) with
        | none => simp [hl, hchk] at hcm
        | some b =>
          simp only [hl, hchk] at hcm
          cases hrest : compileModuleTablesStackAux T.toIsa lt T.frame.raBytes
              (((Fn.midFromEarlyWithTables lt hint.crossData f.earlyOpt).sig, b) :: extCallees)
              exits nX tables fs hints with
          | error _ => simp [hrest] at hcm
          | ok res =>
            rcases res with ⟨cs, bs⟩
            simp only [hrest, Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
            obtain ⟨hc_inf, hcs_inf⟩ := List.IsInfixAt.append hc
            obtain ⟨hfr, hn, hcal_b, hex_b⟩ := checkAndBoundExtStack_spec hchk
            let mf := Fn.midWithTables lt hint.crossData f
            let bound : Sym → Nat := fun g =>
              match extCallees.find? (fun q => q.1.1 == g) with | some q => q.2 | none => 0
            have hcal : ∀ g as bs', (g, as, bs') ∈ mf.ext.callees →
                T.FnSpecRoStack host RoState.empty g (legalEnv lt (Env.ofModule M Γ) g as bs')
                  (bound g) nX ∧
                Rega.effFrameStack T.toIsa hint mf.ext mf.tables (T.toIsa.stackArgCount mf.as) +
                  T.frame.raBytes + bound g ≤ b := by
              intro g as bs' hg; obtain ⟨bg, hlk, hle⟩ := hcal_b (g, as, bs') hg
              have hmem := lookupBound_mem hlk
              have hbd_eq : bound g = bg := by
                dsimp only [bound]
                cases hfnd : extCallees.find? (fun q => q.1.1 == g) with
                | none => have hnot := List.find?_eq_none.mp hfnd _ hmem; simp at hnot
                | some q =>
                  exact hext_eq q (List.mem_of_find?_eq_some hfnd) _ hmem
                    (beq_iff_eq.mp (find?_pred (p := fun q : SigEntry × Nat => q.1.1 == g) hfnd))
              rw [hbd_eq]; exact ⟨hext _ hmem, hle⟩
            have hex : ∀ g ∈ mf.ext.exits, T.Defined host g ∧ nX ≤ b :=
              fun g hg => ⟨hexits g (hex_b g hg).1, (hex_b g hg).2⟩
            have hfdef : T.Defined host f.name := defined_of_lowerFnStack (f := mf) hl hc_inf
            have hfspec := compileFnWithTablesStack_correct_iso T hfs host lt hint mf.ext mf.tables
              f (Env.ofModule M Γ) b nX bound hfwf hfsupp hl hc_inf hu hfr hn
              (ofModule_sig_iso hnd hfM Γ) hfwp hcal hex (htables.mono (checkTablesIn_sub htin))
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨f, List.mem_cons_self, rfl, hfdef, hfspec⟩
            · have hext' : ∀ q ∈ (mf.sig, b) :: extCallees,
                  T.FnSpecRoStack host RoState.empty q.1.1
                    (legalEnv lt (Env.ofModule M Γ) q.1.1 q.1.2.1 q.1.2.2) q.2 nX := fun q hq =>
                (List.mem_cons.mp hq).elim (· ▸ hfspec) (hext q)
              have hext_disj' : ∀ q ∈ (mf.sig, b) :: extCallees, q.1.1 ∉ fs.map Fn.name := by
                intro q hq hm; rcases List.mem_cons.mp hq with rfl | hq'
                · exact hfsnd'.1 hm
                · exact hext_disj q hq' (List.mem_cons_of_mem f.name hm)
              have hext_eq' : ∀ q₁ ∈ (mf.sig, b) :: extCallees, ∀ q₂ ∈ (mf.sig, b) :: extCallees,
                  q₁.1.1 = q₂.1.1 → q₁.2 = q₂.2 := by
                intro q₁ hq₁ q₂ hq₂ hsym
                rcases List.mem_cons.mp hq₁ with rfl | hq₁' <;>
                  rcases List.mem_cons.mp hq₂ with rfl | hq₂'
                · rfl
                · exact absurd (hsym.symm ▸ List.mem_cons_self) (hext_disj q₂ hq₂')
                · exact absurd (hsym ▸ List.mem_cons_self) (hext_disj q₁ hq₁')
                · exact hext_eq q₁ hq₁' q₂ hq₂' hsym
              obtain ⟨g, hg, heqn, hgdef, hgspec⟩ :=
                compileTablesStackAux_sound_aux T hfs host lt M Γ hnd exits nX tables hexits
                  htables hrest hcs_inf hu hfsnd'.2
                  (fun g hg => hfns g (List.mem_cons_of_mem f hg)) hext' hext_eq' hext_disj' p hp'
              exact ⟨g, List.mem_cons_of_mem f hg, heqn, hgdef, hgspec⟩

/-- Whole-module soundness for `compileModuleTablesStack` (`<= std3`, `0` `Claims/*` diff):
produces `T.FnSpecRoStack` for arbitrary `ro : RoState`, arbitrary stack-passed argument counts
(`>6` x64 / `>8` Arm64), and `.callTable` indirect dispatch. -/
theorem compileModuleTablesStack_sound (T : Target) (hfs : FrameStackOk T) (host : T.mach.Host)
    (ro : RoState) (lt : LegalTarget) (M : Module) (Γ : Env) (extCallees : List (SigEntry × Nat))
    (exits : List Sym) (nX : Nat) (tables : List CallTable)
    (hints : List T.toIsa.Hints) (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModuleTablesStack T.toIsa lt T.frame.raBytes extCallees exits nX tables
      M.fns hints = .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hacyc : M.checkAcyclic = true) (hwf : ∀ f ∈ M.fns, f.Wf)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSourceTables lt = true)
    (hwp : ∀ f ∈ M.fns, ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hext : ∀ p ∈ extCallees,
      T.FnSpecRoStack host RoState.empty p.1.1
        (legalEnv lt (Env.ofModule M Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 nX)
    (hext_uniq : (∀ p ∈ extCallees, ∀ q ∈ extCallees, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ extCallees, p.1.1 ∉ M.fns.map Fn.name))
    (hexits : ∀ g ∈ exits, T.Defined host g)
    (htables : T.TablesOk host tables) :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      T.FnSpecRoStack host ro p.1
        (legalEnv lt (Env.ofModule M Γ) p.1 (lt.legalSig f.as) (lt.legalSig f.rs)) p.2 nX := by
  dsimp only [compileModuleTablesStack] at hcm
  split at hcm
  · rename_i fnCode bs haux
    simp only [Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
    have hMod := (Module.moduleOk_of_checkAcyclic hacyc hwf hwp).ofModule
    intro p hp
    obtain ⟨f, hf, hnm, hdef, hspec0⟩ :=
      compileTablesStackAux_sound_aux T hfs host lt M Γ hMod.nodup exits nX tables hexits htables
        haux (List.IsInfixAt.append hc).1 hu (List.nodup_append.mp hMod.nodup).1
        (fun f hf => let ⟨pre, post, hs⟩ := List.mem_iff_append.mp hf
          ⟨hf, hwf f hf, hsupp f hf, (hMod.fnsOk pre f post hs).2.2⟩)
        hext hext_uniq.1 hext_uniq.2 p hp
    exact ⟨f, hf, hnm, hdef, fnSpecRoStack_of_empty_ro hspec0⟩
  · cases hcm

theorem compileModuleTablesStackAux_bounds_names {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleTablesStackAux I lt raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) → bounds.map Prod.fst = fs.map Fn.name
  | _, [], [], _, _, h => by dsimp only [compileModuleTablesStackAux] at h; cases h; rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by
    dsimp only [compileModuleTablesStackAux] at h; cases h
  | _, f :: fs, hint :: _, _, _, h => by
    dsimp only [compileModuleTablesStackAux] at h
    split at h
    · split at h
      · split at h <;> try (simp at h; done)
        split at h <;> try (simp at h; done)
        rename_i hrest
        simp only [Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact congrArg (f.name :: ·) (compileModuleTablesStackAux_bounds_names hrest)
      · cases h
    · cases h

theorem compileModuleTablesStack_bounds_names {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (h : compileModuleTablesStack I lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)) : bounds.map Prod.fst = fs.map Fn.name := by
  dsimp only [compileModuleTablesStack] at h
  split at h
  · rename_i haux; simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ compileModuleTablesStackAux_bounds_names haux
  · cases h

theorem compileModuleTablesStackAux_supportsSourceTables {I : Isa} {lt : LegalTarget}
    {raBytes : Nat} {exits : List Sym} {nX : Nat} {tables : List CallTable} :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List I.Hints}
      {code : List I.Directive} {bounds : List (Sym × Nat)},
      compileModuleTablesStackAux I lt raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) → ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true
  | _, [], [], _, _, _, _, hf => nomatch hf
  | _, [], _ :: _, _, _, h, _, _ | _, _ :: _, [], _, _, h, _, _ => by
    dsimp only [compileModuleTablesStackAux] at h; cases h
  | _, f :: fs, hint :: _, _, _, h, g, hg => by
    dsimp only [compileModuleTablesStackAux] at h
    cases hs : (f.earlyOpt).body.supportsSourceTables lt
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hs, ↓reduceIte] at h
      split at h
      · split at h <;> try (simp at h; done)
        split at h <;> try (simp at h; done)
        rename_i hrest
        exact (List.mem_cons.mp hg).elim (· ▸ hs)
          (compileModuleTablesStackAux_supportsSourceTables hrest g)
      · cases h

theorem compileModuleTablesStack_supportsSourceTables {I : Isa} {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {fs : List Fn} {hints : List I.Hints} {code : List I.Directive} {bounds : List (Sym × Nat)}
    (h : compileModuleTablesStack I lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds)) : ∀ f ∈ fs, (f.earlyOpt).body.supportsSourceTables lt = true := by
  dsimp only [compileModuleTablesStack] at h
  split at h
  · rename_i haux; exact compileModuleTablesStackAux_supportsSourceTables haux
  · cases h

theorem compileModuleTablesStackAux_code_labels {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (lt : LegalTarget) (raBytes : Nat) (exits : List Sym) (nX : Nat) (tables : List CallTable) :
    ∀ {extCallees : List (SigEntry × Nat)} {fs : List Fn} {hints : List T.toIsa.Hints}
      {code : List T.Directive} {bounds : List (Sym × Nat)},
      compileModuleTablesStackAux T.toIsa lt raBytes extCallees exits nX tables fs hints =
        .ok (code, bounds) →
      (fs.map Fn.name).Nodup → fs.all (fun f => fnNameOk f.name) = true →
      (∀ (i : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        ∃ f ∈ fs, l = f.name ∨ ∃ a, l = Rega.lname f.name a) ∧
      (∀ (i j : Nat) (l : Sym), code[i]? = some (T.frame.label l) →
        code[j]? = some (T.frame.label l) → i = j)
  | _, [], [], _, _, hcm, _, _ => by
    dsimp only [compileModuleTablesStackAux] at hcm; cases hcm; exact ⟨by simp, by simp⟩
  | _, [], _ :: _, _, _, hcm, _, _ | _, _ :: _, [], _, _, hcm, _, _ => by
    dsimp only [compileModuleTablesStackAux] at hcm; cases hcm
  | _, f :: fs, _ :: _, _, _, hcm, hnd, hok => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    simp only [List.all_cons, Bool.and_eq_true] at hok
    dsimp only [compileModuleTablesStackAux] at hcm
    split at hcm
    · split at hcm
      · split at hcm <;> try (simp at hcm; done)
        rename_i c b hl _
        split at hcm <;> try (simp at hcm; done)
        rename_i cs bs hrest
        simp only [Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
        obtain ⟨ih_mem, ih_uniq⟩ := compileModuleTablesStackAux_code_labels hcl lt raBytes exits nX
          tables hrest hnd.2 hok.2
        have hc_mem : ∀ (i : Nat) (l : Sym), c[i]? = some (T.frame.label l) →
            l = f.name ∨ ∃ a, l = Rega.lname f.name a := fun i l hi =>
          Rega.lowerFnStack_label_mem hcl hl (List.mem_of_getElem? hi)
        refine ⟨fun i l hi => (append_label_mem T.frame.label hc_mem ih_mem i l hi).elim
          (⟨f, List.mem_cons_self, ·⟩) (fun ⟨g, hg, hl'⟩ => ⟨g, List.mem_cons_of_mem f hg, hl'⟩),
          append_label_unique T.frame.label (Rega.lowerFnStack_labelsUnique hcl hl) ih_uniq
            fun i₁ j₁ l hi₁ hj₁ => ?_⟩
        obtain ⟨g, hg, hlg⟩ := ih_mem j₁ l hj₁; have hgok := List.all_eq_true.mp hok.2 g hg
        rcases hc_mem i₁ l hi₁ with rfl | ⟨a, rfl⟩ <;> rcases hlg with hgl | ⟨b, hgl⟩
        · exact hnd.1 g hg hgl.symm
        · exact lname_ne_cross hok.1 hgl.symm
        · exact lname_ne_cross hgok hgl
        · exact hnd.1 g hg (lname_inj_cross hok.1 hgok hgl).1.symm
      · cases hcm
    · cases hcm

theorem compileModuleTablesStack_labelsUnique {T : Target} (hcl : Rega.LabelClean T.toIsa)
    (htcl : EmitTableClean T.toIsa) {lt : LegalTarget} {raBytes : Nat}
    {extCallees : List (SigEntry × Nat)} {exits : List Sym} {nX : Nat} {tables : List CallTable}
    {fs : List Fn} {hints : List T.toIsa.Hints} {code : List T.Directive}
    {bounds : List (Sym × Nat)}
    (hcm : compileModuleTablesStack T.toIsa lt raBytes extCallees exits nX tables fs hints =
      .ok (code, bounds))
    (hnd : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).Nodup)
    (hok : (fs.map Fn.name ++ tables.map CallTable.name ++ exits).all fnNameOk = true) :
    ∀ (i j : Nat) (l : Sym),
      (code ++ exits.map T.frame.label)[i]? = some (T.frame.label l) →
      (code ++ exits.map T.frame.label)[j]? = some (T.frame.label l) → i = j := by
  dsimp only [compileModuleTablesStack] at hcm
  split at hcm
  · rename_i fnCode bs haux
    simp only [Except.ok.injEq, Prod.mk.injEq] at hcm; rcases hcm with ⟨rfl, rfl⟩
    have hnd1 := (List.nodup_append.mp (List.nodup_append.mp hnd).1).1
    have hok1 : fs.all (fun f => fnNameOk f.name) = true := by
      simp only [List.all_append, Bool.and_eq_true, List.all_map] at hok; exact hok.1.1
    obtain ⟨hmem, huniq⟩ := compileModuleTablesStackAux_code_labels hcl lt raBytes exits nX tables
      haux hnd1 hok1
    exact append_tables_exits_labelsUnique hcl htcl hmem huniq hnd hok
  · cases hcm

end LeanQbe.T
