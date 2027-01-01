module

public import LeanQbe.T.Bootstrap0.Sound0Part12
import LeanQbe.T.TargetLemmas
import LeanQbe.T.AbiLemmas

/-!
# Bootstrap Stage B (`Sound0`): End-to-End `leanqbe0Compile` Semantic Soundness

Composes Stage-B per-function soundness (`Sound0Part12.compileFn0_fnSpec` and `compileFn0_defined`)
with module-level loop decomposition (`compileModuleLoop0`), cross-function label uniqueness
(`label0ToSym` / `compileModuleLoop0_host_labelsUnique_linked`), call-acyclic `NodeContracts0`
lifting, and `PrintAsm0` assembly equivalence (`toAmd64Program_printAsm0` /
`toAmd64Program_printModule0`); `Bridge0.ofTFlatModule` end-to-end soundness follows in
`Bridge0Sound`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Bootstrap0

open LeanQbe.T
open LeanQbe.T.Amd64
open Kraken.X64
open Std Std.ExtHashMap

/-! ## 1. `UInt32` Arithmetic & `compileModuleLoop0` Decomposition -/

private theorem u32Max0_ge (a b : UInt32) :
    a.toNat ≤ (u32Max0 a b).toNat ∧ b.toNat ≤ (u32Max0 a b).toNat := by
  dsimp only [u32Max0]
  split
  · rename_i h
    exact ⟨Nat.le_of_lt (by simpa [UInt32.lt_iff_toNat_lt] using h), Nat.le_refl _⟩
  · rename_i h
    have hge : b.toNat ≤ a.toNat := Nat.le_of_not_lt (by
      simpa [UInt32.lt_iff_toNat_lt] using h)
    exact ⟨Nat.le_refl _, hge⟩

/-- `compileModuleLoop0` preserves `revAcc.reverse` as a prefix and its directives do not depend on
`maxSl`. -/
theorem compileModuleLoop0_fst_acc (fns : List TFlatFn0) (idx maxSl : UInt32)
    (revAcc : List Dir0) :
    (compileModuleLoop0 fns idx maxSl revAcc).1 =
      revAcc.reverse ++ (compileModuleLoop0 fns idx 0 []).1 := by
  induction fns generalizing idx maxSl revAcc with
  | nil =>
    dsimp only [compileModuleLoop0]
    rw [revDirAux0_eq, revDirAux0_eq]
    simp only [List.reverse_nil, List.append_nil]
  | cons fn rest ih =>
    dsimp only [compileModuleLoop0]
    rw [ih (idx + 1) (u32Max0 maxSl (compileFn0 idx fn).2)
        (revDirAux0 (compileFn0 idx fn).1 revAcc)]
    rw [ih (idx + 1) (u32Max0 0 (compileFn0 idx fn).2)
        (revDirAux0 (compileFn0 idx fn).1 [])]
    simp only [revDirAux0_eq, List.append_nil, List.reverse_append, List.reverse_reverse,
      List.append_assoc]

/-- The emitted directive list `(compileModuleLoop0 fns idx maxSl []).1` is independent of
`maxSl`. -/
theorem compileModuleLoop0_fst_maxSl (fns : List TFlatFn0) (idx maxSl : UInt32) :
    (compileModuleLoop0 fns idx maxSl []).1 = (compileModuleLoop0 fns idx 0 []).1 := by
  simpa only [List.reverse_nil, List.nil_append] using
    compileModuleLoop0_fst_acc fns idx maxSl []

/-- Single-step unfolding of `(compileModuleLoop0 (fn :: rest) idx maxSl []).1`. -/
theorem compileModuleLoop0_cons (fn : TFlatFn0) (rest : List TFlatFn0) (idx maxSl : UInt32) :
    (compileModuleLoop0 (fn :: rest) idx maxSl []).1 =
      (compileFn0 idx fn).1 ++ (compileModuleLoop0 rest (idx + 1) 0 []).1 := by
  dsimp only [compileModuleLoop0]
  rw [compileModuleLoop0_fst_acc, revDirAux0_eq, List.append_nil, List.reverse_reverse]

/-- Splitting `compileModuleLoop0` directives across `xs ++ ys`. -/
theorem compileModuleLoop0_append (xs ys : List TFlatFn0) (idx maxSl : UInt32) :
    (compileModuleLoop0 (xs ++ ys) idx maxSl []).1 =
      (compileModuleLoop0 xs idx 0 []).1 ++
        (compileModuleLoop0 ys (idx + UInt32.ofNat xs.length) 0 []).1 := by
  induction xs generalizing idx maxSl with
  | nil =>
    dsimp only [List.nil_append, List.length_nil]
    rw [u32_add_zero, compileModuleLoop0_fst_maxSl]
    rfl
  | cons fn rest ih =>
    dsimp only [List.cons_append, List.length_cons]
    rw [compileModuleLoop0_cons, ih (idx + 1) 0, compileModuleLoop0_cons (idx := idx),
      u32_add_ofNat_succ9, List.append_assoc]

/-- Prefix/infix embedding for a single compiled function inside `compileModuleLoop0`. -/
theorem compileModuleLoop0_fn_infix {pre : List TFlatFn0} {fn : TFlatFn0} {post : List TFlatFn0}
    {symName : Sym0 → Sym} {h : Host} {k₀ : Nat} (idx maxSl : UInt32)
    (hinf : (toAmd64Program symName
      (compileModuleLoop0 (pre ++ fn :: post) idx maxSl []).1).IsInfixAt
      (x64ScalarMach.prog h) k₀) :
    (toAmd64Program symName (compileFn0 (idx + UInt32.ofNat pre.length) fn).1).IsInfixAt
      (x64ScalarMach.prog h)
      (k₀ + (toAmd64Program symName (compileModuleLoop0 pre idx 0 []).1).length) := by
  rw [compileModuleLoop0_append, compileModuleLoop0_cons, toAmd64Program_append,
    toAmd64Program_append] at hinf
  exact hinf.append.2.append.1

/-! ## 2. Cross-Function Label Injectivity & `x64ScalarTarget.LabelsUnique` -/

/-- Structural check rejecting `".L_*"` internal label prefixes on symbol names. -/
@[expose] def symNoLocPrefix0 (s : Sym) : Bool :=
  match s.toList with
  | '.' :: 'L' :: '_' :: _ => false
  | _ => true

private theorem nat_repr_inj {m n : Nat} (h : Nat.repr m = Nat.repr n) : m = n := by
  have hl : (Nat.repr m).toList = (Nat.repr n).toList := congrArg String.toList h
  rw [Nat.toList_repr, Nat.toList_repr] at hl
  have hp := congrArg (fun ds => Nat.ofDigitChars 10 ds 0) hl
  rwa [Nat.ofDigitChars_ten_toDigits, Nat.ofDigitChars_ten_toDigits] at hp

private theorem nat_repr_no_underscore (n : Nat) :
    ∀ c ∈ (Nat.repr n).toList, c ≠ '_' := by
  rw [Nat.toList_repr]
  intro c hc he
  subst he
  exact Nat.underscore_not_in_toDigits hc

private theorem split_at_underscore {xs₁ ys₁ xs₂ ys₂ : List Char}
    (hx1 : ∀ c ∈ xs₁, c ≠ '_') (hx2 : ∀ c ∈ xs₂, c ≠ '_')
    (h : xs₁ ++ '_' :: ys₁ = xs₂ ++ '_' :: ys₂) : xs₁ = xs₂ ∧ ys₁ = ys₂ := by
  induction xs₁ generalizing xs₂ with
  | nil =>
    cases xs₂ with
    | nil => injection h with _ hy; exact ⟨rfl, hy⟩
    | cons y _ =>
      injection h with hxy _; exact absurd hxy.symm (hx2 y List.mem_cons_self)
  | cons x xs₁ ih =>
    cases xs₂ with
    | nil => injection h with hxy _; exact absurd hxy (hx1 x List.mem_cons_self)
    | cons y xs₂ =>
      injection h with hxy htail; subst hxy
      have hrec := ih (fun c hc => hx1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => hx2 c (List.mem_cons_of_mem _ hc)) htail
      exact ⟨congrArg (x :: ·) hrec.1, hrec.2⟩

private theorem label0ToSym_loc_toList (symName : Sym0 → Sym) (fnId lblId : UInt32) :
    (label0ToSym symName (.loc fnId lblId)).toList =
      '.' :: 'L' :: '_' :: ((Nat.repr fnId.toNat).toList ++
        '_' :: (Nat.repr lblId.toNat).toList) := by
  change (".L_" ++ Nat.repr fnId.toNat ++ "_" ++ Nat.repr lblId.toNat).toList = _
  rw [String.toList_append, String.toList_append, String.toList_append,
    List.append_assoc, List.append_assoc]
  rfl

/-- `.L_{fn}_{lbl}` label strings have prefix `".L_"` (`symNoLocPrefix0 = false`). -/
theorem symNoLocPrefix0_loc {symName : Sym0 → Sym} (fnId lblId : UInt32) :
    symNoLocPrefix0 (label0ToSym symName (.loc fnId lblId)) = false := by
  dsimp only [symNoLocPrefix0]
  rw [label0ToSym_loc_toList]
  rfl

/-- `.L_{fn₁}_{lbl₁} = .L_{fn₂}_{lbl₂}` implies `fn₁ = fn₂ ∧ lbl₁ = lbl₂`. -/
theorem label0ToSym_loc_inj {symName : Sym0 → Sym} {fn₁ lbl₁ fn₂ lbl₂ : UInt32}
    (h : label0ToSym symName (.loc fn₁ lbl₁) = label0ToSym symName (.loc fn₂ lbl₂)) :
    fn₁ = fn₂ ∧ lbl₁ = lbl₂ := by
  have hl := congrArg String.toList h
  rw [label0ToSym_loc_toList, label0ToSym_loc_toList] at hl
  injection hl with _ hl1; injection hl1 with _ hl2; injection hl2 with _ hl3
  obtain ⟨hf, hl'⟩ := split_at_underscore (nat_repr_no_underscore fn₁.toNat)
    (nat_repr_no_underscore fn₂.toNat) hl3
  exact ⟨u32_ext7 (nat_repr_inj (String.ext hf)), u32_ext7 (nat_repr_inj (String.ext hl'))⟩

theorem label0ToSym_loc_ne_sym {symName : Sym0 → Sym} {fnId lblId : UInt32} {s : Sym}
    (hs : symNoLocPrefix0 s = true) :
    label0ToSym symName (.loc fnId lblId) ≠ s := fun he => by
  have h1 := congrArg symNoLocPrefix0 he
  rw [symNoLocPrefix0_loc, hs] at h1
  cases h1

private theorem not_label_mem_1 {l : Sym} {i : Instr} :
    x64Frame.label l ∉ [.instr i] := fun h => by cases List.mem_singleton.mp h

private theorem not_label_mem_2 {l : Sym} {i₁ i₂ : Instr} :
    x64Frame.label l ∉ [.instr i₁, .instr i₂] := fun h => by
  rcases List.mem_cons.mp h with h | h
  · cases h
  · exact not_label_mem_1 h

private theorem not_label_mem_3 {l : Sym} {i₁ i₂ i₃ : Instr} :
    x64Frame.label l ∉ [.instr i₁, .instr i₂, .instr i₃] := fun h => by
  rcases List.mem_cons.mp h with h | h
  · cases h
  · exact not_label_mem_2 h

private theorem dir0ToAmd64_not_label (symName : Sym0 → Sym) (d0 : Dir0) (l : Sym)
    (hnl : ∀ l0, d0 ≠ .label l0) : x64Frame.label l ∉ dir0ToAmd64 symName d0 := by
  cases d0 with
  | label l0 => exact absurd rfl (hnl l0)
  | movzx32 w _ _ | ldMem w _ _ =>
    cases w <;> exact not_label_mem_1
  | movsx wd _ ws _ =>
    cases wd <;> cases ws <;> exact not_label_mem_1
  | spAdd isSub _ | spAddReg isSub _ | unary _ isSub _ =>
    cases isSub <;> exact not_label_mem_1
  | divCore w isS _ =>
    cases w <;> cases isS <;> first | exact not_label_mem_3 | exact not_label_mem_2
  | movRR _ _ _ | movRI _ _ | stMem _ _ _ | ldSlot _ _ | stSlot _ _ | ldSlotIdx _ _
  | stSlotIdx _ _ | aluRR _ _ _ _ | shiftCl _ _ _ | shMaskCl _ | cmpRR _ _ _
  | testbRR _ _ | setcc _ _ | cmovcc _ _ _ _ | mulq _ | jmp _ | jcc _ _ | callSym _ | ret =>
    exact not_label_mem_1

private theorem dir0ToAmd64_label_iff (symName : Sym0 → Sym) (d0 : Dir0) (l : Sym) :
    x64Frame.label l ∈ dir0ToAmd64 symName d0 ↔
      ∃ l0, d0 = .label l0 ∧ l = label0ToSym symName l0 := by
  by_cases hdl : ∃ l0, d0 = .label l0
  · obtain ⟨l0, rfl⟩ := hdl
    refine ⟨fun h => ⟨l0, rfl, ?_⟩, fun ⟨_, he, hl⟩ => ?_⟩
    · cases List.mem_singleton.mp h; rfl
    · cases he; subst hl; exact List.mem_singleton.mpr rfl
  · exact ⟨fun h => absurd h (dir0ToAmd64_not_label symName d0 l fun l0 he => hdl ⟨l0, he⟩),
      fun ⟨l0, he, _⟩ => absurd ⟨l0, he⟩ hdl⟩

private theorem getElem?_append_inj {α : Type} {xs ys : List α} {x : α} {i j : Nat}
    (hx : ∀ (i j : Nat), xs[i]? = some x → xs[j]? = some x → i = j)
    (hy : ∀ (i j : Nat), ys[i]? = some x → ys[j]? = some x → i = j)
    (hd : ∀ (i j : Nat), xs[i]? = some x → ys[j]? = some x → False)
    (hi : (xs ++ ys)[i]? = some x) (hj : (xs ++ ys)[j]? = some x) : i = j := by
  by_cases hilt : i < xs.length <;> by_cases hjlt : j < xs.length
  · rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    exact hx i j hi hj
  · rw [List.getElem?_append_left hilt] at hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt hjlt)] at hj
    exact absurd hj (hd i (j - xs.length) hi)
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
    rw [List.getElem?_append_left hjlt] at hj
    exact absurd hi (hd j (i - xs.length) hj)
  · have hile := Nat.le_of_not_lt hilt; have hjle := Nat.le_of_not_lt hjlt
    rw [List.getElem?_append_right hile] at hi; rw [List.getElem?_append_right hjle] at hj
    have heq := hy (i - xs.length) (j - xs.length) hi hj
    calc i = (i - xs.length) + xs.length := (Nat.sub_add_cancel hile).symm
      _ = (j - xs.length) + xs.length := congrArg (· + xs.length) heq
      _ = j := Nat.sub_add_cancel hjle

private theorem toAmd64Program_labOk0 (symName : Sym0 → Sym) (S : Label0 → Prop)
    (dirs : List Dir0) (hlab : LabOk0 S dirs)
    (hinj : ∀ l₁ l₂, S l₁ → S l₂ → label0ToSym symName l₁ = label0ToSym symName l₂ → l₁ = l₂) :
    (∀ (i : Nat) (l : Sym), (toAmd64Program symName dirs)[i]? = some (x64Frame.label l) →
      ∃ l0, S l0 ∧ l = label0ToSym symName l0) ∧
    (∀ (i j : Nat) (l : Sym),
      (toAmd64Program symName dirs)[i]? = some (x64Frame.label l) →
      (toAmd64Program symName dirs)[j]? = some (x64Frame.label l) → i = j) := by
  induction dirs with
  | nil =>
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | cons d0 rest ih =>
    have hrest : LabOk0 S rest :=
      ⟨fun i j l hi hj => Nat.succ.inj (hlab.1 (i + 1) (j + 1) l hi hj),
        fun l hl => hlab.2 l (List.mem_cons_of_mem _ hl)⟩
    obtain ⟨ih_mem, ih_uniq⟩ := ih hrest
    have hprog_cons : toAmd64Program symName (d0 :: rest) =
        dir0ToAmd64 symName d0 ++ toAmd64Program symName rest := List.flatMap_cons
    by_cases hdl : ∃ l0, d0 = .label l0
    · obtain ⟨l0, rfl⟩ := hdl
      have hS0 : S l0 := hlab.2 l0 List.mem_cons_self
      have hnin_rest : .label l0 ∉ rest := fun hm => by
        obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hm
        have hget : (Dir0.label l0 :: rest)[k + 1]? = some (.label l0) := by
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hk, he]
        exact Nat.zero_ne_add_one k (hlab.1 0 (k + 1) l0 rfl hget)
      have hnin_prog : x64Frame.label (label0ToSym symName l0) ∉
          toAmd64Program symName rest := fun hm => by
        obtain ⟨d', hd', hdl'⟩ := List.mem_flatMap.mp hm
        obtain ⟨l2, rfl, hl2⟩ := (dir0ToAmd64_label_iff symName d' _).mp hdl'
        have heq2 := hinj l0 l2 hS0 (hlab.2 l2 (List.mem_cons_of_mem _ hd')) hl2
        subst heq2; exact hnin_rest hd'
      rw [hprog_cons, show dir0ToAmd64 symName (.label l0) =
        [x64Frame.label (label0ToSym symName l0)] from rfl, List.singleton_append]
      refine ⟨fun i l hi => ?_, fun i j l hi hj => ?_⟩
      · cases i with
        | zero => cases hi; exact ⟨l0, hS0, rfl⟩
        | succ k => exact ih_mem k l hi
      · cases i with
        | zero =>
          cases hi
          cases j with
          | zero => rfl
          | succ j' =>
            rw [List.getElem?_cons_succ] at hj
            exact absurd (List.mem_of_getElem? hj) hnin_prog
        | succ i' =>
          cases j with
          | zero =>
            cases hj; rw [List.getElem?_cons_succ] at hi
            exact absurd (List.mem_of_getElem? hi) hnin_prog
          | succ j' => exact congrArg Nat.succ (ih_uniq i' j' l hi hj)
    · have hnol : ∀ x, x64Frame.label x ∉ dir0ToAmd64 symName d0 :=
        fun x => dir0ToAmd64_not_label symName d0 x fun l0 he => hdl ⟨l0, he⟩
      refine ⟨fun i l hi => ?_, fun i j l hi hj => ?_⟩
      · rw [hprog_cons] at hi
        by_cases hlt : i < (dir0ToAmd64 symName d0).length
        · rw [List.getElem?_append_left hlt] at hi
          exact absurd (List.mem_of_getElem? hi) (hnol l)
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
          exact ih_mem (i - (dir0ToAmd64 symName d0).length) l hi
      · rw [hprog_cons] at hi hj
        exact getElem?_append_inj
          (fun _ _ h1 _ => absurd (List.mem_of_getElem? h1) (hnol l))
          (fun a b ha hb => ih_uniq a b l ha hb)
          (fun _ _ h1 _ => hnol l (List.mem_of_getElem? h1)) hi hj

/-- Characterization of all AT&T label directives emitted across `fns` by `compileModuleLoop0`. -/
@[expose] def modCodeLabelsPred0 (symName : Sym0 → Sym) (fns : List TFlatFn0) (idx0 : UInt32)
    (l : Sym) : Prop :=
  (∃ fn ∈ fns, l = symName fn.name) ∨
  ∃ (k : Nat) (_hk : k < fns.length) (j : UInt32),
    1 ≤ j.toNat ∧ j.toNat < 2 ^ 31 ∧
    l = label0ToSym symName (.loc (idx0 + UInt32.ofNat k) j)

/-- Structural label-membership & cross-function uniqueness for `compileModuleLoop0`. -/
theorem compileModuleLoop0_code_labels (symName : Sym0 → Sym) :
    ∀ (fns : List TFlatFn0) (idx0 maxSl : UInt32),
      idx0.toNat + fns.length < 2 ^ 32 →
      (∀ fn ∈ fns, fn.okGuardsFull = true) →
      (fns.map (fun fn => symName fn.name)).Nodup →
      (∀ fn ∈ fns, symNoLocPrefix0 (symName fn.name) = true) →
      let code := toAmd64Program symName (compileModuleLoop0 fns idx0 maxSl []).1
      (∀ (i : Nat) (l : Sym), code[i]? = some (x64Frame.label l) →
        modCodeLabelsPred0 symName fns idx0 l) ∧
      (∀ (i j : Nat) (l : Sym), code[i]? = some (x64Frame.label l) →
        code[j]? = some (x64Frame.label l) → i = j) := by
  intro fns
  induction fns with
  | nil =>
    intro idx0 maxSl _ _ _ _
    dsimp only [compileModuleLoop0, revDirAux0, toAmd64Program, List.flatMap_nil]
    exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  | cons fn rest ih =>
    intro idx0 maxSl hidx_bd hg_all hnd hnoloc
    have hnd_cons := List.nodup_cons.mp hnd
    have hnd_hd : ∀ g ∈ rest, symName g.name ≠ symName fn.name := fun g hg he =>
      hnd_cons.1 (List.mem_map.mpr ⟨g, hg, he⟩)
    have hg_fn : fn.okGuardsFull = true := hg_all fn List.mem_cons_self
    have hg_rest : ∀ g ∈ rest, g.okGuardsFull = true := fun g hg =>
      hg_all g (List.mem_cons_of_mem _ hg)
    have hnoloc_fn : symNoLocPrefix0 (symName fn.name) = true := hnoloc fn List.mem_cons_self
    have hnoloc_rest : ∀ g ∈ rest, symNoLocPrefix0 (symName g.name) = true := fun g hg =>
      hnoloc g (List.mem_cons_of_mem _ hg)
    have hidx_lt : idx0.toNat + 1 < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _) hidx_bd
    have hidx1 : (idx0 + 1).toNat = idx0.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt hidx_lt]
    have hbd_rest : (idx0 + 1).toNat + rest.length < 2 ^ 32 := by
      rw [hidx1, Nat.add_assoc, Nat.add_comm 1 rest.length]; exact hidx_bd
    obtain ⟨ih_mem, ih_uniq⟩ := ih (idx0 + 1) 0 hbd_rest hg_rest hnd_cons.2 hnoloc_rest
    let Sfn : Label0 → Prop := fun l =>
      l = .sym fn.name ∨ ∃ j : UInt32, 1 ≤ j.toNat ∧ j.toNat < 2 ^ 31 ∧ l = .loc idx0 j
    have hlab_fn := (compileFn0_labOk0 idx0 fn hg_fn).2
    have hinj_fn : ∀ l₁ l₂, Sfn l₁ → Sfn l₂ →
        label0ToSym symName l₁ = label0ToSym symName l₂ → l₁ = l₂ := by
      rintro l₁ l₂ (rfl | ⟨j₁, _, _, rfl⟩) (rfl | ⟨j₂, _, _, rfl⟩) he
      · rfl
      · exact absurd he.symm (label0ToSym_loc_ne_sym hnoloc_fn)
      · exact absurd he (label0ToSym_loc_ne_sym hnoloc_fn)
      · obtain ⟨_, hj⟩ := label0ToSym_loc_inj he; subst hj; rfl
    obtain ⟨hc_mem, hc_uniq⟩ := toAmd64Program_labOk0 symName Sfn _ hlab_fn hinj_fn
    let c := toAmd64Program symName (compileFn0 idx0 fn).1
    let cs := toAmd64Program symName (compileModuleLoop0 rest (idx0 + 1) 0 []).1
    have hcode_eq : toAmd64Program symName (compileModuleLoop0 (fn :: rest) idx0 maxSl []).1 =
        c ++ cs := by
      rw [compileModuleLoop0_cons, toAmd64Program_append]
    have hfn_pred : ∀ (i : Nat) l, c[i]? = some (x64Frame.label l) →
        modCodeLabelsPred0 symName (fn :: rest) idx0 l := by
      intro i l hi
      obtain ⟨l0, (rfl | ⟨j, hj1, hj2, rfl⟩), rfl⟩ := hc_mem i l hi
      · exact Or.inl ⟨fn, List.mem_cons_self, rfl⟩
      · refine Or.inr ⟨0, Nat.zero_lt_succ _, j, hj1, hj2, ?_⟩
        rw [u32_add_zero]
    have hrest_pred : ∀ (i : Nat) l, cs[i]? = some (x64Frame.label l) →
        modCodeLabelsPred0 symName (fn :: rest) idx0 l := by
      intro i l hi
      rcases ih_mem i l hi with ⟨g, hg, rfl⟩ | ⟨k, hk, j, hj1, hj2, rfl⟩
      · exact Or.inl ⟨g, List.mem_cons_of_mem _ hg, rfl⟩
      · refine Or.inr ⟨k + 1, Nat.succ_lt_succ hk, j, hj1, hj2, ?_⟩
        rw [u32_add_ofNat_succ9]
    have hdisj : ∀ (i₁ j₁ : Nat) l, c[i₁]? = some (x64Frame.label l) →
        cs[j₁]? = some (x64Frame.label l) → False := by
      intro i₁ j₁ l hi₁ hj₁
      obtain ⟨l0, hl0, rfl⟩ := hc_mem i₁ l hi₁
      rcases ih_mem j₁ _ hj₁ with ⟨g, hg, hl_eq⟩ | ⟨k, hk, j₂, _, _, hl_eq⟩
      · rcases hl0 with rfl | ⟨j, _, _, rfl⟩
        · exact hnd_hd g hg hl_eq.symm
        · exact label0ToSym_loc_ne_sym (hnoloc_rest g hg) hl_eq
      · rcases hl0 with rfl | ⟨j₁, _, _, rfl⟩
        · exact label0ToSym_loc_ne_sym hnoloc_fn hl_eq.symm
        · obtain ⟨hidx_eq, _⟩ := label0ToSym_loc_inj hl_eq
          have h1 : idx0.toNat = ((idx0 + 1) + UInt32.ofNat k).toNat :=
            congrArg UInt32.toNat hidx_eq
          have hlt_k : (idx0 + 1).toNat + k < 2 ^ 32 :=
            Nat.lt_trans (Nat.add_lt_add_left hk _) hbd_rest
          rw [u32_add_ofNat_lt7 hlt_k, hidx1, Nat.add_assoc] at h1
          exact Nat.ne_of_lt (Nat.lt_add_of_pos_right (Nat.add_pos_left Nat.zero_lt_one k)) h1
    dsimp only
    rw [hcode_eq]
    refine ⟨fun i l hi => ?_, fun i j l hi hj =>
      getElem?_append_inj (fun a b ha hb => hc_uniq a b l ha hb)
        (fun a b ha hb => ih_uniq a b l ha hb) (fun a b ha hb => hdisj a b l ha hb) hi hj⟩
    by_cases hilt : i < c.length
    · rw [List.getElem?_append_left hilt] at hi; exact hfn_pred i l hi
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hilt)] at hi
      exact hrest_pred (i - c.length) l hi

/-- All label symbols defined in a list of x64 `Directive`s. -/
@[expose] def dirLabels0 (p : List Kraken.X64.Directive) : List Sym :=
  p.filterMap fun | .label l => some l | _ => none

private theorem dirLabels0_map_label (xs : List Sym) :
    dirLabels0 (xs.map x64Frame.label) = xs := by
  induction xs with
  | nil => rfl
  | cons x _ ih =>
    simp only [dirLabels0, List.map_cons, List.filterMap_cons]
    exact congrArg (x :: ·) ih

/-- Any label directive at index `i` of `p` belongs to `dirLabels0 p`. -/
theorem mem_dirLabels0_of_getElem? {p : List Kraken.X64.Directive} {i : Nat} {l : Sym}
    (hi : p[i]? = some (x64Frame.label l)) : l ∈ dirLabels0 p :=
  List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hi, rfl⟩

private theorem getElem?_label_inj_of_dirLabels0_nodup {p : List Kraken.X64.Directive}
    {i j : Nat} {l : Sym} (hnd : (dirLabels0 p).Nodup)
    (hi : p[i]? = some (x64Frame.label l)) (hj : p[j]? = some (x64Frame.label l)) : i = j := by
  induction p generalizing i j with
  | nil => cases hi
  | cons d rest ih =>
    cases d with
    | label l0 =>
      have hnd' := List.nodup_cons.mp hnd
      cases i with
      | zero =>
        cases hi
        cases j with
        | zero => rfl
        | succ _ =>
          rw [List.getElem?_cons_succ] at hj
          exact absurd (mem_dirLabels0_of_getElem? hj) hnd'.1
      | succ i' =>
        cases j with
        | zero =>
          cases hj; rw [List.getElem?_cons_succ] at hi
          exact absurd (mem_dirLabels0_of_getElem? hi) hnd'.1
        | succ j' => exact congrArg Nat.succ (ih hnd'.2 hi hj)
    | instr _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
      cases i with
      | zero => cases hi
      | succ i' =>
        cases j with
        | zero => cases hj
        | succ j' => exact congrArg Nat.succ (ih hnd hi hj)

/-- `x64ScalarTarget.LabelsUnique` and exit `Defined` for any host whose program is
`code ++ exitSyms.map x64Frame.label ++ extProg`. -/
theorem compileModuleLoop0_host_labelsUnique_linked {symName : Sym0 → Sym} {fns : List TFlatFn0}
    {idx0 maxSl : UInt32} {exitSyms : List Sym} {extProg : List Kraken.X64.Directive} {h : Host}
    (hprog : x64ScalarMach.prog h =
      toAmd64Program symName (compileModuleLoop0 fns idx0 maxSl []).1 ++
        exitSyms.map x64Frame.label ++ extProg)
    (hbd : idx0.toNat + fns.length < 2 ^ 32) (hg : ∀ fn ∈ fns, fn.okGuardsFull = true)
    (hnd : (fns.map (fun fn => symName fn.name) ++ exitSyms ++ dirLabels0 extProg).Nodup)
    (hnoloc_fns : ∀ fn ∈ fns, symNoLocPrefix0 (symName fn.name) = true)
    (hnoloc_ex : ∀ g ∈ exitSyms, symNoLocPrefix0 g = true)
    (hnoloc_ext : ∀ l ∈ dirLabels0 extProg, symNoLocPrefix0 l = true) :
    x64ScalarTarget.LabelsUnique h ∧ ∀ g ∈ exitSyms, x64ScalarTarget.Defined h g := by
  have hnd_split := List.nodup_append.mp (by simpa only [List.append_assoc] using hnd)
  obtain ⟨hmem, huniq⟩ := compileModuleLoop0_code_labels symName fns idx0 maxSl hbd hg
    hnd_split.1 hnoloc_fns
  let code := toAmd64Program symName (compileModuleLoop0 fns idx0 maxSl []).1
  let exCode := exitSyms.map x64Frame.label
  let tail := exCode ++ extProg
  have htail_labs : dirLabels0 tail = exitSyms ++ dirLabels0 extProg := by
    simp only [tail, exCode, dirLabels0, List.filterMap_append]; rw [← dirLabels0,
      dirLabels0_map_label]
  have htail_nd : (dirLabels0 tail).Nodup := htail_labs ▸ hnd_split.2.1
  have hnoloc_tail : ∀ l ∈ dirLabels0 tail, symNoLocPrefix0 l = true := fun l hl => by
    rw [htail_labs, List.mem_append] at hl
    exact hl.elim (hnoloc_ex l) (hnoloc_ext l)
  have hdisj : ∀ (i₁ j₁ : Nat) (l : Sym), code[i₁]? = some (x64Frame.label l) →
      tail[j₁]? = some (x64Frame.label l) → False := fun i₁ j₁ l hi₁ hj₁ => by
    have hl_mem : l ∈ dirLabels0 tail := mem_dirLabels0_of_getElem? hj₁
    rcases hmem i₁ l hi₁ with ⟨fn, hfn, heq⟩ | ⟨_, _, j, _, _, heq⟩
    · exact hnd_split.2.2 _ (List.mem_map_of_mem hfn) _ (htail_labs ▸ hl_mem) heq.symm
    · exact label0ToSym_loc_ne_sym (hnoloc_tail l hl_mem) heq.symm
  refine ⟨fun i j l hi hj => ?_, fun g hg_mem => ?_⟩
  · rw [hprog, List.append_assoc] at hi hj
    exact getElem?_append_inj (fun a b ha hb => huniq a b l ha hb)
      (fun a b ha hb => getElem?_label_inj_of_dirLabels0_nodup htail_nd ha hb)
      (fun a b ha hb => hdisj a b l ha hb) hi hj
  · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hg_mem
    refine ⟨code.length + k, ?_⟩
    rw [hprog, List.append_assoc]
    change (code ++ (exCode ++ extProg))[code.length + k]? = some (x64Frame.label g)
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [List.length_map]; exact hk),
      List.getElem?_eq_getElem (by rw [List.length_map]; exact hk), List.getElem_map, hgk]

/-! ## 3. Acyclic Call Graph, Stack Bounds, & `NodeContracts0` Lifting -/

/-- `(name, as, rs)` signature tuple for `TFlatFn0`. -/
@[expose] def TFlatFn0.sig0 (fn : TFlatFn0) : Sym0 × List Ty0 × List Ty0 :=
  (fn.name, fn.as, fn.rs)

/-- `(name, as, rs)` signature tuple for `ExtSig0`. -/
@[expose] def ExtSig0.sig0 (ex : ExtSig0) : Sym0 × List Ty0 × List Ty0 :=
  (ex.name, ex.as, ex.rs)

/-- Structural boolean equality on `Ty0`. -/
@[expose] def ty0Eq0 : Ty0 → Ty0 → Bool
  | .bool, .bool | .b8, .b8 | .b16, .b16 | .b32, .b32 | .b64, .b64 => true
  | _, _ => false

/-- Structural boolean equality on `List Ty0`. -/
@[expose] def ty0ListEq0 : List Ty0 → List Ty0 → Bool
  | [], [] => true
  | a :: as, b :: bs => ty0Eq0 a b && ty0ListEq0 as bs
  | _, _ => false

private theorem ty0Eq0_iff_eq {a b : Ty0} : ty0Eq0 a b = true ↔ a = b := by
  cases a <;> cases b <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩

private theorem ty0ListEq0_iff_eq {a b : List Ty0} : ty0ListEq0 a b = true ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
  | cons a as ih =>
    cases b with
    | nil => exact ⟨fun h => Bool.noConfusion h, fun h => by cases h⟩
    | cons b bs =>
      dsimp only [ty0ListEq0]
      simp only [Bool.and_eq_true, ty0Eq0_iff_eq, ih, List.cons.injEq]

/-- Decidable equality on `(Sym0 × List Ty0 × List Ty0)`. -/
@[expose] def sigEq0 (a b : Sym0 × List Ty0 × List Ty0) : Bool :=
  (a.1 == b.1) && (ty0ListEq0 a.2.1 b.2.1 && ty0ListEq0 a.2.2 b.2.2)

theorem sigEq0_iff_eq {a b : Sym0 × List Ty0 × List Ty0} :
    sigEq0 a b = true ↔ a = b := by
  rcases a with ⟨fa, asa, bsa⟩
  rcases b with ⟨fb, asb, bsb⟩
  simp only [sigEq0, Bool.and_eq_true, beq_iff_eq, ty0ListEq0_iff_eq, Prod.mk.injEq]

mutual
/-- Computable check that all `.call`/`.tailCall` targets stay in `allowed` and `.exit` targets in
`exits`. -/
@[expose] def TFlat0.checkCallsOk0 (allowed : List (Sym0 × List Ty0 × List Ty0))
    (curRs : List Ty0) (exits : List Sym0) : TFlat0 → Bool
  | .let1 _ _ k | .let2Umulw64 _ _ k | .load _ _ k | .store _ _ _ k =>
    k.checkCallsOk0 allowed curRs exits
  | .call f as bs _ k =>
    allowed.any (sigEq0 (f, as, bs)) && k.checkCallsOk0 allowed curRs exits
  | .tailCall f as _ => allowed.any (sigEq0 (f, as, curRs))
  | .exit f _ _ => exits.any (fun e => f == e)
  | .jnz _ t e => t.checkCallsOk0 allowed curRs exits && e.checkCallsOk0 allowed curRs exits
  | .group bodies k =>
    blocksCheckCallsOk0 allowed curRs exits bodies && k.checkCallsOk0 allowed curRs exits
  | .jump _ _ | .ret _ | .hlt => true

@[expose] def blocksCheckCallsOk0 (allowed : List (Sym0 × List Ty0 × List Ty0))
    (curRs : List Ty0) (exits : List Sym0) : List (List Ty0 × TFlat0) → Bool
  | [] => true
  | (_, b) :: rest => b.checkCallsOk0 allowed curRs exits &&
      blocksCheckCallsOk0 allowed curRs exits rest
end

/-- Computable callees-first acyclicity checker across `mod.fns`. -/
@[expose] def TFlatModule0.checkFnsCallsOk0 (exits : List Sym0)
    (extSigs : List (Sym0 × List Ty0 × List Ty0)) :
    List (Sym0 × List Ty0 × List Ty0) → List TFlatFn0 → Bool
  | _, [] => true
  | allowed, fn :: rest =>
    fn.body.checkCallsOk0 (allowed ++ extSigs) fn.rs exits &&
    TFlatModule0.checkFnsCallsOk0 exits extSigs (allowed ++ [fn.sig0]) rest

/-- Whole-module `TFlatModule0` acyclicity + symbol-disjointness checker. -/
@[expose] def TFlatModule0.checkAcyclic0 (mod : TFlatModule0) : Bool :=
  listNodup (mod.fns.map TFlatFn0.name ++ mod.externs.map ExtSig0.name) &&
  TFlatModule0.checkFnsCallsOk0 mod.exits (mod.externs.map ExtSig0.sig0) [] mod.fns

/-- Look up a stack bound by `Sym0` in `List (Sym0 × Nat)`. -/
@[expose] def lookupBound0 (bounds : List (Sym0 × Nat)) (f : Sym0) : Option Nat :=
  (bounds.find? (fun p => p.1 == f)).map Prod.snd

mutual
/-- Compute minimum required caller stack bound `n` satisfying `NodeContracts0` bounds. -/
@[expose] def TFlat0.computeBound0 (curFrame nX : Nat) (bounds : List (Sym0 × Nat)) :
    TFlat0 → Option Nat
  | .let1 _ _ k | .let2Umulw64 _ _ k | .load _ _ k | .store _ _ _ k =>
    k.computeBound0 curFrame nX bounds
  | .call f _ _ _ k =>
    match lookupBound0 bounds f, k.computeBound0 curFrame nX bounds with
    | some bf, some r => some (Nat.max (curFrame + 8 + bf) r)
    | _, _ => none
  | .tailCall f _ _ => lookupBound0 bounds f
  | .exit _ _ _ => some nX
  | .jnz _ t e =>
    match t.computeBound0 curFrame nX bounds, e.computeBound0 curFrame nX bounds with
    | some nt, some ne => some (Nat.max nt ne)
    | _, _ => none
  | .group bodies k =>
    match blocksComputeBound0 curFrame nX bounds bodies, k.computeBound0 curFrame nX bounds with
    | some nb, some nk => some (Nat.max nb nk)
    | _, _ => none
  | .jump _ _ | .ret _ | .hlt => some 0

@[expose] def blocksComputeBound0 (curFrame nX : Nat) (bounds : List (Sym0 × Nat)) :
    List (List Ty0 × TFlat0) → Option Nat
  | [] => some 0
  | (_, b) :: rest =>
    match b.computeBound0 curFrame nX bounds, blocksComputeBound0 curFrame nX bounds rest with
    | some nb, some nr => some (Nat.max nb nr)
    | _, _ => none
end

/-- Incremental callees-first bound calculator mirroring `compileModuleLoop0` indices. -/
@[expose] def compileModuleBoundsLoop0 (nX : Nat) :
    List TFlatFn0 → UInt32 → List (Sym0 × Nat) → Option (List (Sym0 × Nat))
  | [], _, acc => some acc
  | fn :: rest, idx, acc =>
    let curFrame := x64FrameSize (compileFn0 idx fn).2.toNat
    match fn.body.computeBound0 curFrame nX acc with
    | some req =>
      let b := Nat.max curFrame req
      if Nat.ble (b + 8) (2 ^ 64) then
        compileModuleBoundsLoop0 nX rest (idx + 1) ((fn.name, b) :: acc)
      else none
    | none => none

/-- Compute valid stack bounds for `mod.fns` given extern bounds and `nX`. -/
@[expose] def TFlatModule0.computeBounds0 (mod : TFlatModule0) (extBounds : List (Sym0 × Nat))
    (nX : Nat) : Option (List (Sym0 × Nat)) :=
  if mod.externs.all (fun ex => match lookupBound0 extBounds ex.name with
      | some b => Nat.ble (b + 8) (2 ^ 64)
      | none => false) then
    compileModuleBoundsLoop0 nX mod.fns 0 extBounds
  else none

mutual
/-- Combined call-acyclicity & stack-frame bound predicate on `TFlat0` subtrees. -/
@[expose] def CallsAcyclic0 (curRs : List Ty0) (bound : Sym0 → Nat)
    (allowed : List (Sym0 × List Ty0 × List Ty0)) (exits : List Sym0)
    (curFrame n nX : Nat) : TFlat0 → Prop
  | .let1 _ _ k | .let2Umulw64 _ _ k | .load _ _ k | .store _ _ _ k =>
    CallsAcyclic0 curRs bound allowed exits curFrame n nX k
  | .call f as bs _ k =>
    (f, as, bs) ∈ allowed ∧ curFrame + 8 + bound f ≤ n ∧
    CallsAcyclic0 curRs bound allowed exits curFrame n nX k
  | .tailCall f as _ => (f, as, curRs) ∈ allowed ∧ bound f ≤ n
  | .exit f _ _ => f ∈ exits ∧ nX ≤ n
  | .jnz _ t e =>
    CallsAcyclic0 curRs bound allowed exits curFrame n nX t ∧
    CallsAcyclic0 curRs bound allowed exits curFrame n nX e
  | .group bodies k =>
    BlocksCallsAcyclic0 curRs bound allowed exits curFrame n nX bodies ∧
    CallsAcyclic0 curRs bound allowed exits curFrame n nX k
  | .jump _ _ | .ret _ | .hlt => True

@[expose] def BlocksCallsAcyclic0 (curRs : List Ty0) (bound : Sym0 → Nat)
    (allowed : List (Sym0 × List Ty0 × List Ty0)) (exits : List Sym0)
    (curFrame n nX : Nat) : List (List Ty0 × TFlat0) → Prop
  | [] => True
  | (_, b) :: rest =>
    CallsAcyclic0 curRs bound allowed exits curFrame n nX b ∧
    BlocksCallsAcyclic0 curRs bound allowed exits curFrame n nX rest
end

/-- Whole-module acyclic call & stack-bound contract for `mod` at `nX`. -/
@[expose] def ModBoundsOk0 (mod : TFlatModule0) (nX : Nat) (bound : Sym0 → Nat) : Prop :=
  (∀ ex ∈ mod.externs, bound ex.name + 8 ≤ 2 ^ 64) ∧
  ∀ pre fn post, mod.fns = pre ++ fn :: post →
    let fnIdx := UInt32.ofNat pre.length
    x64FrameSize (compileFn0 fnIdx fn).2.toNat ≤ bound fn.name ∧
    bound fn.name + 8 ≤ 2 ^ 64 ∧
    CallsAcyclic0 fn.rs bound (pre.map TFlatFn0.sig0 ++ mod.externs.map ExtSig0.sig0)
      mod.exits (x64FrameSize (compileFn0 fnIdx fn).2.toNat) (bound fn.name) nX fn.body

private theorem sizeOf_group_bodies_lt (bodies : List (List Ty0 × TFlat0)) (k : TFlat0) :
    sizeOf bodies < sizeOf (TFlat0.group bodies k) := by
  simp only [TFlat0.group.sizeOf_spec]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left Nat.zero_lt_one) (Nat.le_add_right _ _)

private theorem sizeOf_group_k_lt (bodies : List (List Ty0 × TFlat0)) (k : TFlat0) :
    sizeOf k < sizeOf (TFlat0.group bodies k) := by
  simp only [TFlat0.group.sizeOf_spec]
  exact Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _)

private theorem sizeOf_cons_snd_lt (ts : List Ty0) (b : TFlat0)
    (rest : List (List Ty0 × TFlat0)) :
    sizeOf b < sizeOf ((ts, b) :: rest) := by
  simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _))
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))

private theorem sizeOf_cons_tl_lt (p : List Ty0 × TFlat0) (rest : List (List Ty0 × TFlat0)) :
    sizeOf rest < sizeOf (p :: rest) := by
  simp only [List.cons.sizeOf_spec]
  exact Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _)

private theorem nodeContracts0_of_callsAcyclic0_aux {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {ctx : LegalCtx0} {ns : UInt32} {n nX : Nat} {bound : Sym0 → Nat}
    {allowed : List (Sym0 × List Ty0 × List Ty0)} {exits : List Sym0} {rs : List Ty0}
    (hctx_rs : ctx.curRs = rs)
    (hallowed : ∀ f as bs, (f, as, bs) ∈ allowed →
      x64ScalarTarget.Defined h (symName f) ∧
      x64ScalarTarget.FnSpec h (symName f)
        (Γ (symName f) (ty0ListToTy as) (ty0ListToTy bs)) (bound f) nX)
    (hexits : ∀ f ∈ exits, x64ScalarTarget.Defined h (symName f)) :
    ∀ (sz : Nat) (node : TFlat0), sizeOf node ≤ sz →
      CallsAcyclic0 rs bound allowed exits (x64FrameSize ns.toNat) n nX node →
      NodeContracts0 h symName Γ ctx ns n nX node := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro node hsz hc
    cases node with
    | let1 _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.let1.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ih _ hk k (Nat.le_refl _) hc
    | let2Umulw64 _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.let2Umulw64.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ih _ hk k (Nat.le_refl _) hc
    | load _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.load.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ih _ hk k (Nat.le_refl _) hc
    | store _ _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.store.sizeOf_spec]
        exact Nat.lt_add_of_pos_left
          (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)) hsz
      exact ih _ hk k (Nat.le_refl _) hc
    | call f as bs _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.call.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left
          (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _) _)) hsz
      obtain ⟨hd, hs⟩ := hallowed f as bs hc.1
      exact ⟨⟨bound f, hc.2.1, hd, hs⟩, ih _ hk k (Nat.le_refl _) hc.2.2⟩
    | tailCall f as _ =>
      obtain ⟨hd, hs⟩ := hallowed f as rs hc.1
      refine ⟨bound f, hc.2, hd, ?_⟩
      rw [hctx_rs]; exact hs
    | exit f _ _ => exact ⟨hc.2, hexits f hc.1⟩
    | jnz _ t e =>
      have ht : sizeOf t < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.jnz.sizeOf_spec]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _))
          (Nat.le_add_right _ _)) hsz
      have he : sizeOf e < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.jnz.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ⟨ih _ ht t (Nat.le_refl _) hc.1, ih _ he e (Nat.le_refl _) hc.2⟩
    | group bodies k =>
      have hbs_lt : sizeOf bodies < sz := Nat.lt_of_lt_of_le (sizeOf_group_bodies_lt bodies k) hsz
      have hk_lt : sizeOf k < sz := Nat.lt_of_lt_of_le (sizeOf_group_k_lt bodies k) hsz
      refine ⟨?_, ih _ hk_lt k (Nat.le_refl _) hc.2⟩
      have hbl : ∀ bs, sizeOf bs < sz →
          BlocksCallsAcyclic0 rs bound allowed exits (x64FrameSize ns.toNat) n nX bs →
          BlocksContracts0 h symName Γ ctx ns n nX bs := by
        intro bs
        induction bs with
        | nil => intro _ _; trivial
        | cons hd tl ihb =>
          intro hlt hbc
          rcases hd with ⟨ts, b⟩
          exact ⟨ih _ (Nat.lt_trans (sizeOf_cons_snd_lt ts b tl) hlt) b (Nat.le_refl _) hbc.1,
            ihb (Nat.lt_trans (sizeOf_cons_tl_lt (ts, b) tl) hlt) hbc.2⟩
      exact hbl bodies hbs_lt hc.1
    | jump _ _ | ret _ | hlt => trivial

/-- Bridge `CallsAcyclic0` directly to `NodeContracts0`. -/
theorem nodeContracts0_of_callsAcyclic0 {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {ctx : LegalCtx0} {ns : UInt32} {n nX : Nat} {bound : Sym0 → Nat}
    {allowed : List (Sym0 × List Ty0 × List Ty0)} {exits : List Sym0} {node : TFlat0}
    (hc : CallsAcyclic0 ctx.curRs bound allowed exits (x64FrameSize ns.toNat) n nX node)
    (hallowed : ∀ f as bs, (f, as, bs) ∈ allowed →
      x64ScalarTarget.Defined h (symName f) ∧
      x64ScalarTarget.FnSpec h (symName f)
        (Γ (symName f) (ty0ListToTy as) (ty0ListToTy bs)) (bound f) nX)
    (hexits : ∀ f ∈ exits, x64ScalarTarget.Defined h (symName f)) :
    NodeContracts0 h symName Γ ctx ns n nX node :=
  nodeContracts0_of_callsAcyclic0_aux rfl hallowed hexits (sizeOf node) node (Nat.le_refl _) hc

private theorem optMax_eq_some {oa ob : Option Nat} {req n : Nat}
    (h : (match oa, ob with | some a, some b => some (Nat.max a b) | _, _ => none) = some req)
    (hle : req ≤ n) : ∃ a b, oa = some a ∧ ob = some b ∧ a ≤ n ∧ b ≤ n := by
  cases oa with
  | none => cases h
  | some a =>
    cases ob with
    | none => cases h
    | some b =>
      cases h
      exact ⟨a, b, rfl, rfl, Nat.le_trans (Nat.le_max_left ..) hle,
        Nat.le_trans (Nat.le_max_right ..) hle⟩

private theorem optCallMax_eq_some {c : Nat} {oa ob : Option Nat} {req n : Nat}
    (h : (match oa, ob with | some a, some b => some (Nat.max (c + a) b) | _, _ => none) = some req)
    (hle : req ≤ n) : ∃ a b, oa = some a ∧ ob = some b ∧ c + a ≤ n ∧ b ≤ n := by
  cases oa with
  | none => cases h
  | some a =>
    cases ob with
    | none => cases h
    | some b =>
      cases h
      exact ⟨a, b, rfl, rfl, Nat.le_trans (Nat.le_max_left ..) hle,
        Nat.le_trans (Nat.le_max_right ..) hle⟩

private theorem callsAcyclic0_of_checks (curRs : List Ty0) (bound : Sym0 → Nat)
    (allowed : List (Sym0 × List Ty0 × List Ty0)) (exits : List Sym0)
    (curFrame nX : Nat) (boundsList : List (Sym0 × Nat))
    (hagree : ∀ p ∈ allowed, lookupBound0 boundsList p.1 = some (bound p.1)) :
    ∀ (sz : Nat) (node : TFlat0) (n req : Nat), sizeOf node ≤ sz →
      node.checkCallsOk0 allowed curRs exits = true →
      node.computeBound0 curFrame nX boundsList = some req →
      req ≤ n →
      CallsAcyclic0 curRs bound allowed exits curFrame n nX node := by
  intro sz
  induction sz using Nat.strongRecOn with
  | ind sz ih =>
    intro node n req hsz hc hb hle
    cases node with
    | let1 _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.let1.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ih _ hk k n req (Nat.le_refl _) hc hb hle
    | let2Umulw64 _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.let2Umulw64.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ih _ hk k n req (Nat.le_refl _) hc hb hle
    | load _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.load.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      exact ih _ hk k n req (Nat.le_refl _) hc hb hle
    | store _ _ _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.store.sizeOf_spec]
        exact Nat.lt_add_of_pos_left
          (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _)) hsz
      exact ih _ hk k n req (Nat.le_refl _) hc hb hle
    | call f as bs _ k =>
      have hk : sizeOf k < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.call.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left
          (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _) _) _)) hsz
      dsimp only [TFlat0.checkCallsOk0] at hc
      rw [Bool.and_eq_true, List.any_eq_true] at hc
      obtain ⟨⟨p, hp, hpe⟩, hck⟩ := hc
      rw [sigEq0_iff_eq] at hpe; subst hpe
      obtain ⟨bf, rk, hbf, hrk, hbf_le, hrk_le⟩ := optCallMax_eq_some hb hle
      have hbf_eq : bf = bound f := Option.some.inj (hbf.symm.trans (hagree (f, as, bs) hp))
      exact ⟨hp, hbf_eq ▸ hbf_le, ih _ hk k n rk (Nat.le_refl _) hck hrk hrk_le⟩
    | tailCall f as _ =>
      dsimp only [TFlat0.checkCallsOk0] at hc; rw [List.any_eq_true] at hc
      obtain ⟨p, hp, hpe⟩ := hc
      rw [sigEq0_iff_eq] at hpe; subst hpe
      have heq : req = bound f := Option.some.inj (hb.symm.trans (hagree (f, as, curRs) hp))
      exact ⟨hp, heq ▸ hle⟩
    | exit f _ _ =>
      dsimp only [TFlat0.checkCallsOk0] at hc; rw [List.any_eq_true] at hc
      obtain ⟨g, hg, hge⟩ := hc
      have hfg : f = g := beq_iff_eq.mp hge
      cases hb
      exact ⟨hfg ▸ hg, hle⟩
    | jnz _ t e =>
      have ht : sizeOf t < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.jnz.sizeOf_spec]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.add_pos_left Nat.zero_lt_one _))
          (Nat.le_add_right _ _)) hsz
      have he : sizeOf e < sz := Nat.lt_of_lt_of_le (by
        simp only [TFlat0.jnz.sizeOf_spec]
        exact Nat.lt_add_of_pos_left (Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one _) _)) hsz
      dsimp only [TFlat0.checkCallsOk0] at hc; rw [Bool.and_eq_true] at hc
      obtain ⟨nt, ne, hnt, hne, hnt_le, hne_le⟩ := optMax_eq_some hb hle
      exact ⟨ih _ ht t n nt (Nat.le_refl _) hc.1 hnt hnt_le,
        ih _ he e n ne (Nat.le_refl _) hc.2 hne hne_le⟩
    | group bodies k =>
      have hbs_lt : sizeOf bodies < sz := Nat.lt_of_lt_of_le (sizeOf_group_bodies_lt bodies k) hsz
      have hk_lt : sizeOf k < sz := Nat.lt_of_lt_of_le (sizeOf_group_k_lt bodies k) hsz
      dsimp only [TFlat0.checkCallsOk0] at hc; rw [Bool.and_eq_true] at hc
      obtain ⟨nb, nk, hnb, hnk, hnb_le, hnk_le⟩ := optMax_eq_some hb hle
      refine ⟨?_, ih _ hk_lt k n nk (Nat.le_refl _) hc.2 hnk hnk_le⟩
      have hbl : ∀ bs reqB, sizeOf bs < sz →
          blocksCheckCallsOk0 allowed curRs exits bs = true →
          blocksComputeBound0 curFrame nX boundsList bs = some reqB →
          reqB ≤ n →
          BlocksCallsAcyclic0 curRs bound allowed exits curFrame n nX bs := by
        intro bs
        induction bs with
        | nil => intro _ _ _ _ _; trivial
        | cons hd tl ihb =>
          intro reqB hlt hbc hbb hble
          rcases hd with ⟨ts, b⟩
          dsimp only [blocksCheckCallsOk0] at hbc; rw [Bool.and_eq_true] at hbc
          obtain ⟨nb1, nr, hnb1, hnr, hnb1_le, hnr_le⟩ := optMax_eq_some hbb hble
          exact ⟨ih _ (Nat.lt_trans (sizeOf_cons_snd_lt ts b tl) hlt) b n nb1 (Nat.le_refl _)
              hbc.1 hnb1 hnb1_le,
            ihb nr (Nat.lt_trans (sizeOf_cons_tl_lt (ts, b) tl) hlt) hbc.2 hnr hnr_le⟩
      exact hbl bodies nb hbs_lt hc.1 hnb hnb_le
    | jump _ _ | ret _ | hlt => trivial

private theorem lookupBound0_cons_ne {g f : Sym0} {b : Nat} {acc : List (Sym0 × Nat)}
    (hne : g ≠ f) : lookupBound0 ((g, b) :: acc) f = lookupBound0 acc f := by
  have hbeq : (g == f) = false := Bool.eq_false_iff.mpr fun hb => hne (beq_iff_eq.mp hb)
  dsimp only [lookupBound0, List.find?]; rw [hbeq]

private theorem compileModuleBoundsLoop0_acc_mono (nX : Nat)
    (fns : List TFlatFn0) (idx : UInt32) (acc out : List (Sym0 × Nat))
    (h : compileModuleBoundsLoop0 nX fns idx acc = some out)
    (f : Sym0) (hnf : f ∉ fns.map TFlatFn0.name) :
    lookupBound0 out f = lookupBound0 acc f := by
  induction fns generalizing idx acc with
  | nil =>
    dsimp only [compileModuleBoundsLoop0] at h; cases h; rfl
  | cons fn rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnf
    dsimp only [compileModuleBoundsLoop0] at h
    cases hreq : fn.body.computeBound0 (x64FrameSize (compileFn0 idx fn).2.toNat) nX acc with
    | none => rw [hreq] at h; cases h
    | some req =>
      rw [hreq] at h; dsimp only at h
      split at h
      · rw [ih (idx + 1) _ h hnf.2, lookupBound0_cons_ne (Ne.symm hnf.1)]
      · cases h

private theorem compileModuleBoundsLoop0_spec (nX : Nat)
    (seen rest : List TFlatFn0) (acc out : List (Sym0 × Nat))
    (hnd : (seen.map TFlatFn0.name ++ rest.map TFlatFn0.name).Nodup)
    (hloop : compileModuleBoundsLoop0 nX rest (UInt32.ofNat seen.length) acc = some out)
    (hacc_disj : ∀ exName ∈ acc.map Prod.fst, exName ∉ rest.map TFlatFn0.name)
    (exits : List Sym0) (extSigs : List (Sym0 × List Ty0 × List Ty0))
    (hext : ∀ p ∈ extSigs, p.1 ∉ (seen ++ rest).map TFlatFn0.name ∧
      lookupBound0 acc p.1 ≠ none)
    (hchk : TFlatModule0.checkFnsCallsOk0 exits extSigs (seen.map TFlatFn0.sig0) rest = true)
    (hseen : ∀ g ∈ seen, lookupBound0 acc g.name ≠ none)
    (pre : List TFlatFn0) (fn : TFlatFn0) (post : List TFlatFn0)
    (hsp : rest = pre ++ fn :: post) :
    let fnIdx := UInt32.ofNat (seen.length + pre.length)
    let bound := fun sym => (lookupBound0 out sym).getD 0
    x64FrameSize (compileFn0 fnIdx fn).2.toNat ≤ bound fn.name ∧
    bound fn.name + 8 ≤ 2 ^ 64 ∧
    CallsAcyclic0 fn.rs bound
      ((seen ++ pre).map TFlatFn0.sig0 ++ extSigs)
      exits (x64FrameSize (compileFn0 fnIdx fn).2.toNat) (bound fn.name) nX fn.body := by
  induction rest generalizing seen acc pre with
  | nil => cases pre <;> cases hsp
  | cons g rest ih =>
    have hnd' := List.nodup_append.mp hnd
    have hg_nd := List.nodup_cons.mp hnd'.2.1
    dsimp only [compileModuleBoundsLoop0] at hloop
    cases hreq : g.body.computeBound0
        (x64FrameSize (compileFn0 (UInt32.ofNat seen.length) g).2.toNat) nX acc with
    | none => rw [hreq] at hloop; cases hloop
    | some req =>
      rw [hreq] at hloop; dsimp only at hloop
      split at hloop
      · rename_i hble
        let b := Nat.max (x64FrameSize (compileFn0 (UInt32.ofNat seen.length) g).2.toNat) req
        have hb8 : b + 8 ≤ 2 ^ 64 := Nat.le_of_ble_eq_true hble
        have hgnin_rest : g.name ∉ rest.map TFlatFn0.name := hg_nd.1
        have hout_g : lookupBound0 out g.name = some b := by
          rw [compileModuleBoundsLoop0_acc_mono nX rest (UInt32.ofNat seen.length + 1)
            ((g.name, b) :: acc) out hloop g.name hgnin_rest]
          simp [lookupBound0]
        cases pre with
        | nil =>
          injection hsp with hgf hrp; subst hgf; subst hrp
          simp only [List.length_nil, Nat.add_zero, List.append_nil]
          have hc_g : g.body.checkCallsOk0 (seen.map TFlatFn0.sig0 ++ extSigs) g.rs exits =
              true := by
            dsimp only [TFlatModule0.checkFnsCallsOk0] at hchk
            exact (Bool.and_eq_true .. |>.mp hchk).1
          have hagree : ∀ p ∈ seen.map TFlatFn0.sig0 ++ extSigs,
              lookupBound0 acc p.1 = some ((lookupBound0 out p.1).getD 0) := by
            intro p hp
            have hpn : p.1 ∉ (g :: rest).map TFlatFn0.name := by
              rcases List.mem_append.mp hp with hp1 | hp2
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1
                exact fun hm => hnd'.2.2 _ (List.mem_map_of_mem hq) _ hm rfl
              · exact fun hm => (hext p hp2).1 (by
                  rw [List.map_append]; exact List.mem_append_right _ hm)
            have hlk_out := compileModuleBoundsLoop0_acc_mono nX rest (UInt32.ofNat seen.length + 1)
              ((g.name, b) :: acc) out hloop p.1 (fun hm => hpn (List.mem_cons_of_mem _ hm))
            have hne_g : g.name ≠ p.1 := fun he => hpn (he ▸ List.mem_cons_self)
            rw [hlk_out, lookupBound0_cons_ne hne_g]
            have hne : lookupBound0 acc p.1 ≠ none := by
              rcases List.mem_append.mp hp with hp1 | hp2
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp1; exact hseen q hq
              · exact (hext p hp2).2
            cases hlk : lookupBound0 acc p.1 with
            | none => exact absurd hlk hne
            | some v => rfl
          refine ⟨by
              change x64FrameSize (compileFn0 (UInt32.ofNat seen.length) g).2.toNat ≤
                (lookupBound0 out g.name).getD 0
              rw [hout_g]; exact Nat.le_max_left _ _,
            by change (lookupBound0 out g.name).getD 0 + 8 ≤ 2 ^ 64
               rw [hout_g]; exact hb8,
            callsAcyclic0_of_checks g.rs (fun sym => (lookupBound0 out sym).getD 0)
              (seen.map TFlatFn0.sig0 ++ extSigs) exits
              (x64FrameSize (compileFn0 (UInt32.ofNat seen.length) g).2.toNat) nX acc
              hagree (sizeOf g.body) g.body ((lookupBound0 out g.name).getD 0) req
              (Nat.le_refl _) hc_g hreq (by rw [hout_g]; exact Nat.le_max_right _ _)⟩
        | cons p pre' =>
          injection hsp with hgp hrest; subst hgp
          have hnd_next : ((seen ++ [g]).map TFlatFn0.name ++ rest.map TFlatFn0.name).Nodup := by
            simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.singleton_append] using hnd
          have hlen_succ : (UInt32.ofNat (seen ++ [g]).length : UInt32) =
              UInt32.ofNat seen.length + 1 := by
            apply u32_ext7
            rw [List.length_append, List.length_singleton, UInt32.toNat_add, UInt32.toNat_one,
              u32_toNat_ofNat7, u32_toNat_ofNat7, Nat.mod_add_mod]
          rw [← hlen_succ] at hloop
          have hchk_next : TFlatModule0.checkFnsCallsOk0 exits extSigs
              ((seen ++ [g]).map TFlatFn0.sig0) rest = true := by
            dsimp only [TFlatModule0.checkFnsCallsOk0] at hchk
            rw [Bool.and_eq_true] at hchk
            simpa only [List.map_append, List.map_singleton] using hchk.2
          have hacc_disj' : ∀ exName ∈ ((g.name, b) :: acc).map Prod.fst,
              exName ∉ rest.map TFlatFn0.name := fun exName hm =>
            (List.mem_cons.mp hm).elim (fun h => by rw [h]; exact hgnin_rest)
              (fun hm' hf => hacc_disj exName hm' (List.mem_cons_of_mem _ hf))
          have hext' : ∀ q ∈ extSigs, q.1 ∉ ((seen ++ [g]) ++ rest).map TFlatFn0.name ∧
              lookupBound0 ((g.name, b) :: acc) q.1 ≠ none := by
            intro q hq
            have hq1 := hext q hq
            refine ⟨by simpa only [List.map_append, List.append_assoc, List.singleton_append]
              using hq1.1, ?_⟩
            have hne : g.name ≠ q.1 := fun he => hq1.1 (by
              rw [List.map_append]; exact List.mem_append_right _ (he ▸ List.mem_cons_self))
            rw [lookupBound0_cons_ne hne]; exact hq1.2
          have hseen' : ∀ q ∈ seen ++ [g], lookupBound0 ((g.name, b) :: acc) q.name ≠ none := by
            intro q hq
            rcases List.mem_append.mp hq with hqs | hqg
            · by_cases he : g.name = q.name
              · rw [he]; simp [lookupBound0]
              · rw [lookupBound0_cons_ne he]; exact hseen q hqs
            · cases List.mem_singleton.mp hqg; simp [lookupBound0]
          have hih := ih (seen ++ [g]) ((g.name, b) :: acc) hnd_next hloop hacc_disj'
            hext' hchk_next hseen' pre' hrest
          simpa only [List.length_append, List.length_cons, List.length_singleton,
            List.length_nil, List.append_assoc, List.singleton_append, Nat.zero_add,
            Nat.add_assoc, Nat.add_comm 1 pre'.length] using hih
      · cases hloop

private theorem checkAcyclic0_parts {mod : TFlatModule0} (h : mod.checkAcyclic0 = true) :
    (mod.fns.map TFlatFn0.name ++ mod.externs.map ExtSig0.name).Nodup ∧
    TFlatModule0.checkFnsCallsOk0 mod.exits (mod.externs.map ExtSig0.sig0) [] mod.fns = true := by
  dsimp only [TFlatModule0.checkAcyclic0] at h
  rw [Bool.and_eq_true] at h
  exact ⟨listNodup_nodup h.1, h.2⟩

/-- Any success of `mod.computeBounds0` + `(namesNodup, checkFnsCallsOk0)` constructs
`ModBoundsOk0`. -/
theorem modBoundsOk0_of_parts {mod : TFlatModule0} {extBounds modBounds : List (Sym0 × Nat)}
    {nX : Nat} (hnd : (mod.fns.map TFlatFn0.name ++ mod.externs.map ExtSig0.name).Nodup)
    (hchk : TFlatModule0.checkFnsCallsOk0 mod.exits (mod.externs.map ExtSig0.sig0) [] mod.fns =
      true)
    (hb : mod.computeBounds0 extBounds nX = some modBounds)
    (hext_disj : ∀ exName ∈ extBounds.map Prod.fst, exName ∉ mod.fns.map TFlatFn0.name) :
    ModBoundsOk0 mod nX (fun sym => (lookupBound0 modBounds sym).getD 0) := by
  rw [List.nodup_append] at hnd
  dsimp only [TFlatModule0.computeBounds0] at hb
  split at hb
  · rename_i hall_exts
    rw [List.all_eq_true] at hall_exts
    have hdisj_fns : ∀ p ∈ mod.externs.map ExtSig0.sig0,
        p.1 ∉ ([] ++ mod.fns).map TFlatFn0.name ∧ lookupBound0 extBounds p.1 ≠ none := by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨ex, hex, rfl⟩ := hp
      refine ⟨fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem hex) rfl, ?_⟩
      have he := hall_exts ex hex
      dsimp only [ExtSig0.sig0]
      cases hlk : lookupBound0 extBounds ex.name with
      | none => rw [hlk] at he; cases he
      | some _ => simp
    have hloop := fun pre fn post hsp =>
      compileModuleBoundsLoop0_spec nX [] mod.fns extBounds modBounds
        (by simpa only [List.map_nil, List.nil_append] using hnd.1)
        hb hext_disj mod.exits
        (mod.externs.map ExtSig0.sig0) hdisj_fns hchk (fun _ hm => nomatch hm) pre fn post hsp
    refine ⟨fun ex hex => ?_, fun pre fn post hsp => ?_⟩
    · have hlk_ext := hall_exts ex hex
      cases hlk : lookupBound0 extBounds ex.name with
      | none => rw [hlk] at hlk_ext; cases hlk_ext
      | some v =>
        rw [hlk] at hlk_ext
        have hnin : ex.name ∉ mod.fns.map TFlatFn0.name := fun hm =>
          hnd.2.2 _ hm _ (List.mem_map_of_mem hex) rfl
        have hout := compileModuleBoundsLoop0_acc_mono nX mod.fns 0 extBounds modBounds hb
          ex.name hnin
        change (lookupBound0 modBounds ex.name).getD 0 + 8 ≤ 2 ^ 64
        rw [hout, hlk]
        exact Nat.le_of_ble_eq_true hlk_ext
    · simpa using hloop pre fn post hsp
  · cases hb

/-- Any success of `mod.computeBounds0` + `mod.checkAcyclic0` constructs `ModBoundsOk0`. -/
theorem modBoundsOk0_of_computeBounds0 {mod : TFlatModule0}
    {extBounds modBounds : List (Sym0 × Nat)} {nX : Nat} (hacyc : mod.checkAcyclic0 = true)
    (hb : mod.computeBounds0 extBounds nX = some modBounds)
    (hext_disj : ∀ exName ∈ extBounds.map Prod.fst, exName ∉ mod.fns.map TFlatFn0.name) :
    ModBoundsOk0 mod nX (fun sym => (lookupBound0 modBounds sym).getD 0) :=
  let hp := checkAcyclic0_parts hacyc
  modBoundsOk0_of_parts hp.1 hp.2 hb hext_disj

/-! ## 4. Module Soundness (`compileModuleLoop0_sound` & `leanqbe0Compile_fnSpec`) -/

private theorem compileModuleLoop0_sound_prefix {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {mod : TFlatModule0} {nX k₀ : Nat} {bound : Sym0 → Nat}
    (hfit : mod.sigLensFitU32 = true) (hl : legalMod0 mod = 0)
    (hg : mod.okGuardsFull = true)
    (hinf : (toAmd64Program symName (compileModuleLoop0 mod.fns 0 0 []).1).IsInfixAt
      (x64ScalarMach.prog h) k₀)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hmod_bd : ModBoundsOk0 mod nX bound)
    (hext : ∀ ex ∈ mod.externs,
      x64ScalarTarget.Defined h (symName ex.name) ∧
      x64ScalarTarget.FnSpec h (symName ex.name)
        (Γ (symName ex.name) (ty0ListToTy ex.as) (ty0ListToTy ex.rs)) (bound ex.name) nX)
    (hexits : ∀ g ∈ mod.exits, x64ScalarTarget.Defined h (symName g))
    (hwp : ∀ fn ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs) args m Q X →
      wp0 Γ symName fn.rs (pushTup args []) [] Q X fn.body m) :
    ∀ (seen rest : List TFlatFn0), mod.fns = seen ++ rest →
      (∀ g ∈ seen,
        x64ScalarTarget.Defined h (symName g.name) ∧
        x64ScalarTarget.FnSpec h (symName g.name)
          (Γ (symName g.name) (ty0ListToTy g.as) (ty0ListToTy g.rs)) (bound g.name) nX) →
      ∀ fn ∈ rest,
        x64ScalarTarget.Defined h (symName fn.name) ∧
        x64ScalarTarget.FnSpec h (symName fn.name)
          (Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs)) (bound fn.name) nX := by
  have hl_snd := legalMod0_sound mod hl hfit
  have hfns_ok : mod.fns.all TFlatFn0.okGuardsFull = true := by
    simp only [TFlatModule0.okGuardsFull, Bool.and_eq_true] at hg; exact hg.1.2
  have hfns_lt32 : mod.fns.length < 2 ^ 32 := TFlatModule0.okGuardsFull_fns_length hg
  intro seen rest
  induction rest generalizing seen with
  | nil => intro _ _ _ hmem; nomatch hmem
  | cons cur tail ih =>
    intro hsp hseen fn hmem
    have hsplit_cur : mod.fns = seen ++ cur :: tail := hsp
    have hcur_mem : cur ∈ mod.fns := hsp ▸ by simp
    have hcur_legal := hl_snd.2.2 cur hcur_mem
    have hcur_guard : cur.okGuardsFull = true := List.all_eq_true.mp hfns_ok cur hcur_mem
    have hcur_inf := compileModuleLoop0_fn_infix (pre := seen) (fn := cur) (post := tail)
      (symName := symName) 0 0 (hsplit_cur ▸ hinf)
    rw [UInt32.zero_add] at hcur_inf
    have hdef_cur : x64ScalarTarget.Defined h (symName cur.name) :=
      compileFn0_defined (UInt32.ofNat seen.length) cur hcur_guard hcur_inf
    have hcur_bds := hmod_bd.2 seen cur tail hsplit_cur
    dsimp only at hcur_bds
    let sigs := prepSigsFns0 mod.fns (prepSigsExts0 mod.externs [])
    let ctx : LegalCtx0 := LegalCtx0.mk sigs mod.exits cur.rs
    have hallowed : ∀ f as bs,
        (f, as, bs) ∈ seen.map TFlatFn0.sig0 ++ mod.externs.map ExtSig0.sig0 →
        x64ScalarTarget.Defined h (symName f) ∧
        x64ScalarTarget.FnSpec h (symName f)
          (Γ (symName f) (ty0ListToTy as) (ty0ListToTy bs)) (bound f) nX := by
      intro f as bs hmem_a
      rcases List.mem_append.mp hmem_a with hs | he
      · rw [List.mem_map] at hs
        obtain ⟨g, hg_mem, hsig⟩ := hs
        injection hsig with h1 h2
        injection h2 with h2 h3
        subst h1; subst h2; subst h3
        exact hseen g hg_mem
      · rw [List.mem_map] at he
        obtain ⟨ex, hex_mem, hsig⟩ := he
        injection hsig with h1 h2
        injection h2 with h2 h3
        subst h1; subst h2; subst h3
        exact hext ex hex_mem
    have hc_node : NodeContracts0 h symName Γ ctx
        (compileFn0 (UInt32.ofNat seen.length) cur).2 (bound cur.name) nX cur.body :=
      nodeContracts0_of_callsAcyclic0 (ctx := ctx) hcur_bds.2.2 hallowed hexits
    have hspec_wp := compileFn0_fnSpec (h := h) (symName := symName) (Γ := Γ) (ctx := ctx)
      (UInt32.ofNat seen.length) cur (n := bound cur.name) (nX := nX)
      hcur_legal.1 hcur_legal.2.1 rfl hcur_legal.2.2.1 hcur_guard
      hcur_bds.1 hcur_bds.2.1 hcur_inf hu hc_node
    have hspec_cur : x64ScalarTarget.FnSpec h (symName cur.name)
        (Γ (symName cur.name) (ty0ListToTy cur.as) (ty0ListToTy cur.rs)) (bound cur.name) nX :=
      fun args m Q X hΓ => hspec_wp args m Q X (hwp cur hcur_mem args m Q X hΓ)
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact ⟨hdef_cur, hspec_cur⟩
    · refine ih (seen ++ [cur]) (by simpa [List.append_assoc] using hsplit_cur) ?_ fn htail
      intro q hq
      rcases List.mem_append.mp hq with hq_s | hq_c
      · exact hseen q hq_s
      · simp only [List.mem_singleton] at hq_c; subst hq_c; exact ⟨hdef_cur, hspec_cur⟩

/-- General module soundness for `compileModuleLoop0` on any well-formed host `h`. -/
theorem compileModuleLoop0_sound {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {mod : TFlatModule0} {nX k₀ : Nat} {bound : Sym0 → Nat}
    (hl : legalMod0 mod = 0) (hg : mod.okGuardsFull = true)
    (hinf : (toAmd64Program symName (compileModuleLoop0 mod.fns 0 0 []).1).IsInfixAt
      (x64ScalarMach.prog h) k₀)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hmod_bd : ModBoundsOk0 mod nX bound)
    (hext : ∀ ex ∈ mod.externs,
      x64ScalarTarget.Defined h (symName ex.name) ∧
      x64ScalarTarget.FnSpec h (symName ex.name)
        (Γ (symName ex.name) (ty0ListToTy ex.as) (ty0ListToTy ex.rs)) (bound ex.name) nX)
    (hexits : ∀ g ∈ mod.exits, x64ScalarTarget.Defined h (symName g))
    (hwp : ∀ fn ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs) args m Q X →
      wp0 Γ symName fn.rs (pushTup args []) [] Q X fn.body m) :
    ∀ fn ∈ mod.fns,
      x64ScalarTarget.Defined h (symName fn.name) ∧
      x64ScalarTarget.FnSpec h (symName fn.name)
        (Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs)) (bound fn.name) nX :=
  fun fn hmem =>
    compileModuleLoop0_sound_prefix (TFlatModule0.okGuardsFull_sigLensFitU32 hg) hl hg hinf hu
      hmod_bd hext hexits hwp [] mod.fns rfl (fun _ h => nomatch h) fn hmem

theorem legalMod0_eq_zero_of_leanqbe0Compile {mod : TFlatModule0} {dirs : List Dir0}
    {maxSl : UInt32} (hc : leanqbe0Compile mod = .ok dirs maxSl) :
    legalMod0 mod = 0 ∧ dirs = (compileModuleLoop0 mod.fns 0 0 []).1 ∧
    maxSl = (compileModuleLoop0 mod.fns 0 0 []).2 := by
  dsimp only [leanqbe0Compile] at hc
  split at hc
  · rename_i hl
    injection hc with hd hm
    exact ⟨hl, hd.symm, hm.symm⟩
  · cases hc

/-- Headline end-to-end semantic soundness for `leanqbe0Compile`: whenever `leanqbe0Compile mod =
.ok dirs maxSl`, `mod.okGuardsFull = true`, `h` hosts `toAmd64Program symName dirs` with unique
labels, and callees/exits satisfy acyclic contracts `ModBoundsOk0`, every function in `mod.fns`
satisfies `x64ScalarTarget.Defined` and `x64ScalarTarget.FnSpec`. -/
theorem leanqbe0Compile_fnSpec {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {mod : TFlatModule0} {dirs : List Dir0} {maxSl : UInt32} {nX k₀ : Nat} {bound : Sym0 → Nat}
    (hc : leanqbe0Compile mod = .ok dirs maxSl) (hg : mod.okGuardsFull = true)
    (hinf : (toAmd64Program symName dirs).IsInfixAt (x64ScalarMach.prog h) k₀)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hmod_bd : ModBoundsOk0 mod nX bound)
    (hext : ∀ ex ∈ mod.externs,
      x64ScalarTarget.Defined h (symName ex.name) ∧
      x64ScalarTarget.FnSpec h (symName ex.name)
        (Γ (symName ex.name) (ty0ListToTy ex.as) (ty0ListToTy ex.rs)) (bound ex.name) nX)
    (hexits : ∀ g ∈ mod.exits, x64ScalarTarget.Defined h (symName g))
    (hwp : ∀ fn ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs) args m Q X →
      wp0 Γ symName fn.rs (pushTup args []) [] Q X fn.body m) :
    ∀ fn ∈ mod.fns,
      x64ScalarTarget.Defined h (symName fn.name) ∧
      x64ScalarTarget.FnSpec h (symName fn.name)
        (Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs)) (bound fn.name) nX := by
  obtain ⟨hl, rfl, _⟩ := legalMod0_eq_zero_of_leanqbe0Compile hc
  exact compileModuleLoop0_sound hl hg hinf hu hmod_bd hext hexits hwp

theorem layoutOf_congr {p q : List Kraken.X64.Directive} (heq : p = q)
    (hp : x64ScalarProgSmall p = true) (hq : x64ScalarProgSmall q = true) :
    x64ScalarLayout.layoutOf p hp = x64ScalarLayout.layoutOf q hq := by
  subst heq; rfl

/-- Linked concrete-host soundness theorem constructing
`h := x64ScalarLayout.layoutOf (code ++ exits ++ extProg)` so external callees in `mod.externs`
have concrete definitions and `FnSpec` contracts inside `h`. -/
theorem leanqbe0Compile_sound_linked_layout {symName : Sym0 → Sym} {Γ : Env} {mod : TFlatModule0}
    {dirs : List Dir0} {maxSl : UInt32} {nX : Nat} {bound : Sym0 → Nat}
    (extProg : List Kraken.X64.Directive)
    (hc : leanqbe0Compile mod = .ok dirs maxSl) (hg : mod.okGuardsFull = true)
    (hnd : (mod.fns.map (fun fn => symName fn.name) ++ mod.exits.map symName ++
      dirLabels0 extProg).Nodup)
    (hnoloc_fns : ∀ fn ∈ mod.fns, symNoLocPrefix0 (symName fn.name) = true)
    (hnoloc_ex : ∀ g ∈ mod.exits, symNoLocPrefix0 (symName g) = true)
    (hnoloc_ext : ∀ l ∈ dirLabels0 extProg, symNoLocPrefix0 l = true)
    (hsmall : x64ScalarProgSmall
      (toAmd64Program symName dirs ++
        mod.exits.map (fun g => x64Frame.label (symName g)) ++ extProg) = true)
    (hmod_bd : ModBoundsOk0 mod nX bound)
    (hext : ∀ ex ∈ mod.externs,
      let h := x64ScalarLayout.layoutOf
        (toAmd64Program symName dirs ++
          mod.exits.map (fun g => x64Frame.label (symName g)) ++ extProg) hsmall
      x64ScalarTarget.LabelsUnique h →
      x64ScalarTarget.Defined h (symName ex.name) ∧
      x64ScalarTarget.FnSpec h (symName ex.name)
        (Γ (symName ex.name) (ty0ListToTy ex.as) (ty0ListToTy ex.rs)) (bound ex.name) nX)
    (hwp : ∀ fn ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs) args m Q X →
      wp0 Γ symName fn.rs (pushTup args []) [] Q X fn.body m) :
    let h := x64ScalarLayout.layoutOf
      (toAmd64Program symName dirs ++
        mod.exits.map (fun g => x64Frame.label (symName g)) ++ extProg) hsmall
    x64ScalarTarget.LabelsUnique h ∧
    ∀ fn ∈ mod.fns,
      x64ScalarTarget.Defined h (symName fn.name) ∧
      x64ScalarTarget.FnSpec h (symName fn.name)
        (Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs)) (bound fn.name) nX := by
  obtain ⟨hl, hd_eq, _⟩ := legalMod0_eq_zero_of_leanqbe0Compile hc
  let prog := toAmd64Program symName dirs ++
    mod.exits.map (fun g => x64Frame.label (symName g)) ++ extProg
  let h := x64ScalarLayout.layoutOf prog hsmall
  have hl_prog := x64ScalarLayout.prog_layoutOf prog hsmall
  change x64ScalarMach.prog h = prog at hl_prog
  have hprog : x64ScalarMach.prog h =
      toAmd64Program symName (compileModuleLoop0 mod.fns 0 0 []).1 ++
        (mod.exits.map symName).map x64Frame.label ++ extProg := by
    rw [hl_prog]; dsimp only [prog]; rw [hd_eq, List.map_map]; try rfl
  have hfns_g : ∀ fn ∈ mod.fns, fn.okGuardsFull = true := by
    simp only [TFlatModule0.okGuardsFull, Bool.and_eq_true, List.all_eq_true] at hg
    exact hg.1.2
  have hfns_bd : (0 : UInt32).toNat + mod.fns.length < 2 ^ 32 := by
    rw [UInt32.toNat_zero, Nat.zero_add]; exact TFlatModule0.okGuardsFull_fns_length hg
  obtain ⟨hu, hexits⟩ := compileModuleLoop0_host_labelsUnique_linked (symName := symName)
    (fns := mod.fns) (idx0 := 0) (maxSl := 0) (exitSyms := mod.exits.map symName)
    (extProg := extProg) hprog hfns_bd hfns_g hnd hnoloc_fns (fun _ hm => by
      rw [List.mem_map] at hm; obtain ⟨g, hg_mem, rfl⟩ := hm; exact hnoloc_ex g hg_mem)
    hnoloc_ext
  have hinf : (toAmd64Program symName dirs).IsInfixAt (x64ScalarMach.prog h) 0 := by
    rw [hl_prog]
    exact ⟨mod.exits.map (fun g => x64Frame.label (symName g)) ++ extProg,
      by simp only [prog, List.drop_zero, List.append_assoc]⟩
  have hexits' : ∀ g ∈ mod.exits, x64ScalarTarget.Defined h (symName g) := fun g hg_mem =>
    hexits (symName g) (List.mem_map_of_mem hg_mem)
  exact ⟨hu, leanqbe0Compile_fnSpec hc hg hinf hu hmod_bd (fun ex hm => hext ex hm hu) hexits' hwp⟩

/-- Standalone closed-module concrete-host soundness theorem constructing
`h := x64ScalarLayout.layoutOf (code ++ exits)` (`mod.externs = []`) and proving
`x64ScalarTarget.LabelsUnique h` and exit `Defined` automatically. -/
theorem leanqbe0Compile_sound_layout {symName : Sym0 → Sym} {Γ : Env} {mod : TFlatModule0}
    {dirs : List Dir0} {maxSl : UInt32} {nX : Nat} {bound : Sym0 → Nat}
    (hc : leanqbe0Compile mod = .ok dirs maxSl) (hg : mod.okGuardsFull = true)
    (hnd : (mod.fns.map (fun fn => symName fn.name) ++ mod.exits.map symName).Nodup)
    (hnoloc_fns : ∀ fn ∈ mod.fns, symNoLocPrefix0 (symName fn.name) = true)
    (hnoloc_ex : ∀ g ∈ mod.exits, symNoLocPrefix0 (symName g) = true)
    (hsmall : x64ScalarProgSmall
      (toAmd64Program symName dirs ++ mod.exits.map (fun g => x64Frame.label (symName g))) = true)
    (hmod_bd : ModBoundsOk0 mod nX bound)
    (hext_empty : mod.externs = [])
    (hwp : ∀ fn ∈ mod.fns, ∀ (args : Tup Val (ty0ListToTy fn.as)) m Q X,
      Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs) args m Q X →
      wp0 Γ symName fn.rs (pushTup args []) [] Q X fn.body m) :
    let h := x64ScalarLayout.layoutOf
      (toAmd64Program symName dirs ++ mod.exits.map (fun g => x64Frame.label (symName g))) hsmall
    x64ScalarTarget.LabelsUnique h ∧
    ∀ fn ∈ mod.fns,
      x64ScalarTarget.Defined h (symName fn.name) ∧
      x64ScalarTarget.FnSpec h (symName fn.name)
        (Γ (symName fn.name) (ty0ListToTy fn.as) (ty0ListToTy fn.rs)) (bound fn.name) nX := by
  have hres := leanqbe0Compile_sound_linked_layout (Γ := Γ) (extProg := []) hc hg
    (by simpa only [dirLabels0, List.filterMap_nil, List.append_nil] using hnd)
    hnoloc_fns hnoloc_ex (fun _ h => nomatch h)
    (by simpa only [List.append_nil] using hsmall) hmod_bd
    (fun _ hm => by rw [hext_empty] at hm; cases hm) hwp
  have heq := layoutOf_congr (List.append_nil _) (by simpa only [List.append_nil] using hsmall)
    hsmall
  exact heq ▸ hres

/-- Direct single-function specialization of `leanqbe0Compile` returning raw `wp0` soundness without
requiring a fixed caller-supplied `Γ` wrapper on `fn` itself. -/
theorem leanqbe0Compile_singleFn_fnSpec {h : Host} {symName : Sym0 → Sym} {Γ : Env}
    {fn : TFlatFn0} {externs : List ExtSig0} {exits : List Sym0} {dirs : List Dir0}
    {maxSl : UInt32} {n nX k₀ : Nat} {bound : Sym0 → Nat}
    (hc : leanqbe0Compile { fns := [fn], externs := externs, exits := exits } = .ok dirs maxSl)
    (hg : fn.okGuardsFull = true)
    (hext_fit : externs.all (fun ex => listLenFitsU32 ex.as && listLenFitsU32 ex.rs) = true)
    (hinf : (toAmd64Program symName dirs).IsInfixAt (x64ScalarMach.prog h) k₀)
    (hu : x64ScalarTarget.LabelsUnique h)
    (hframe_le : x64FrameSize (compileFn0 0 fn).2.toNat ≤ n) (hn_bd : n + 8 ≤ 2 ^ 64)
    (hcalls : CallsAcyclic0 fn.rs bound (externs.map ExtSig0.sig0) exits
      (x64FrameSize (compileFn0 0 fn).2.toNat) n nX fn.body)
    (hext : ∀ ex ∈ externs,
      x64ScalarTarget.Defined h (symName ex.name) ∧
      x64ScalarTarget.FnSpec h (symName ex.name)
        (Γ (symName ex.name) (ty0ListToTy ex.as) (ty0ListToTy ex.rs)) (bound ex.name) nX)
    (hexits : ∀ g ∈ exits, x64ScalarTarget.Defined h (symName g)) :
    x64ScalarTarget.Defined h (symName fn.name) ∧
    x64ScalarTarget.FnSpec h (symName fn.name)
      (fun (args : Tup Val (ty0ListToTy fn.as)) m Q X =>
        wp0 Γ symName fn.rs (pushTup args []) [] Q X fn.body m) n nX := by
  let mod : TFlatModule0 := { fns := [fn], externs := externs, exits := exits }
  have hg_mod : mod.okGuardsFull = true := by
    simp [mod, TFlatModule0.okGuardsFull, hg, hext_fit]
  obtain ⟨hl, rfl, _⟩ := legalMod0_eq_zero_of_leanqbe0Compile hc
  have hl_snd := legalMod0_sound mod hl (TFlatModule0.okGuardsFull_sigLensFitU32 hg_mod)
  have hfn_l := hl_snd.2.2 fn List.mem_cons_self
  have hfn_inf : (toAmd64Program symName (compileFn0 0 fn).1).IsInfixAt
      (x64ScalarMach.prog h) k₀ := by
    rw [compileModuleLoop0_cons, show (compileModuleLoop0 [] (0 + 1) 0 []).1 = [] from rfl,
      List.append_nil] at hinf
    exact hinf
  have hallowed : ∀ f as bs, (f, as, bs) ∈ externs.map ExtSig0.sig0 →
      x64ScalarTarget.Defined h (symName f) ∧
      x64ScalarTarget.FnSpec h (symName f)
        (Γ (symName f) (ty0ListToTy as) (ty0ListToTy bs)) (bound f) nX := by
    intro f as bs hm
    rw [List.mem_map] at hm
    obtain ⟨ex, hex, hsig⟩ := hm
    injection hsig with h1 h2
    injection h2 with h2 h3
    subst h1; subst h2; subst h3
    exact hext ex hex
  let sigs := prepSigsFns0 mod.fns (prepSigsExts0 mod.externs [])
  let ctx := LegalCtx0.mk sigs exits fn.rs
  have hc_node : NodeContracts0 h symName Γ ctx (compileFn0 0 fn).2 n nX fn.body :=
    nodeContracts0_of_callsAcyclic0 (ctx := ctx) hcalls hallowed hexits
  exact ⟨compileFn0_defined 0 fn hg hfn_inf,
    compileFn0_fnSpec 0 fn hfn_l.1 hfn_l.2.1 rfl hfn_l.2.2.1 hg hframe_le hn_bd
      hfn_inf hu hc_node⟩

/-- Composition of `leanqbe0Compile` with `PrintAsm0.printAsm0`: exact emitted AT&T assembly text
agreement with `Kraken.X64.toATT`. -/
theorem leanqbe0Compile_printAsm0 {symName : Sym0 → Sym} {mod : TFlatModule0}
    {dirs : List Dir0} {maxSl : UInt32} (_hc : leanqbe0Compile mod = .ok dirs maxSl) :
    printAsm0 (toAmd64Program symName dirs) =
      Kraken.X64.toATT (toAmd64Program symName dirs) :=
  toAmd64Program_printAsm0 symName dirs

/-- Composition of `leanqbe0Compile` with `PrintAsm0.printModule0`: exact full-module `.text` +
`.globl` + `Kraken.X64.toATT` output. -/
theorem leanqbe0Compile_printModule0 {fnNames : List String} {symName : Sym0 → Sym}
    {mod : TFlatModule0} {dirs : List Dir0} {maxSl : UInt32}
    (_hc : leanqbe0Compile mod = .ok dirs maxSl) :
    printModule0 fnNames (toAmd64Program symName dirs) =
      ".text\n" ++
        String.join (fnNames.map fun n => s!".globl {n}\n") ++
        if (toAmd64Program symName dirs).isEmpty then ""
        else Kraken.X64.toATT (toAmd64Program symName dirs) ++ "\n" :=
  toAmd64Program_printModule0 fnNames symName dirs

/-! ## 5. Closed Machine Execution Helper (`TargetInit.run_ret1_i64_of_fnSpec`) -/

/-- Run a non-exiting `x64ScalarTarget.FnSpec` returning `i64` directly via `TargetInit`, without
requiring a legacy `Compiled` bundle. -/
theorem TargetInit.run_ret1_i64_of_fnSpec {T : Target} {maxStack maxMem : Nat}
    (I : TargetInit T maxStack maxMem) (h : T.mach.Host) {nm : Sym} {as : List Ty}
    {spec : Spec as [i64]} {b nX : Nat} (hf : T.FnSpec h nm spec b nX)
    (bsMem : List UInt8) (args : Tup Val as) (v : Val i64)
    (hb : b ≤ maxStack) (hbs : bsMem.length ≤ maxMem)
    (hargs : (T.toIsa.assignArgs as).isSome = true)
    {Q : Post [i64]} (hspec : spec args (bsMem.At 0x1000#64) Q (fun _ _ _ _ => False))
    (hQ : ∀ rets m', Q rets m' → rets = (v, ())) :
    Eventually (T.mach.step h)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = v)
      (T.mach.mkState (I.initState b bsMem args) (T.mach.labelAddr h nm)) := by
  have hmem := I.mem_entry b bsMem args hb hbs
  rw [← I.get_sp b bsMem args] at hmem
  refine eventually_weaken _ _ _ _ ?_ (hf args (bsMem.At 0x1000#64) Q
    (fun _ _ _ _ => False) hspec (I.initState b bsMem args) I.ra0 Std.ExtHashMap.emp
    (I.argsIn b bsMem args hargs) (I.raReg b bsMem args)
    (by rw [I.get_sp]; exact I.spEntry) hmem)
  rintro st (⟨hpc, rets, m', hq, hrets, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · have hr := hQ rets m' hq; subst hr
    exact ⟨hpc, I.retsIn_singleton v (T.mach.data st) hrets⟩
  · exact hx.elim

end LeanQbe.T.Bootstrap0
