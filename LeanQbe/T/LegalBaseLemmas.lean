module

public import LeanQbe.T.Legal
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.WPLemmas

/-!
# Base lemmas for `LeanQbe.T.LegalBase` and `LeanQbe.T.LegalEmit`

Provides the `LegalBase`-only helpers sitting strictly below `LegalEmit`, `LegalWfBaseLemmas1`,
`LegalWpBaseLemmas1`, and `LegalCheck1a`:

* Pure `BitVec`, `Bool`, and `ternaryLogic` arithmetic lemmas (`lowMask_and`, `bitVec0_eq_zero`,
  `setWidth_zero_setWidth`, `signExtend_eq_shl_ashr`, `boolCmp_spec`, `ternaryLogic_allOnes`,
  `ternaryLogic_zero`).
* Tuple evaluation and single-op `Wf` combinators (`valsTup`, `TRel_argRel_weaken'`, `sub_trans`,
  `Wf.let1`, `Wf.let2`).
* `TFlat.isLegal` context-extension invariants and single-instruction normal-op lemmas
  (`CtxExtends`, `LvlOk`, `ArgNormal`, `ArgsNormal`, `IsLegalCont`, `OpCode.isPackBridge`,
  `isLegal_let_op1_normal`, `isLegal_let_op2_normal`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Pure `BitVec`, `Bool`, and `ternaryLogic` helpers -/

theorem lowMask_and {n w : Nat} (hnw : n ≤ w) (x : BitVec w) :
    x &&& lowMask n w = (x.setWidth n).setWidth w := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, lowMask, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, BitVec.getLsbD_setWidth]
  by_cases hin : i < n
  · have hiw : w - n + i < w := by omega
    simp [hi, hin, hiw]
  · have hiw : ¬ (w - n + i < w) := by omega
    simp [hi, hin, hiw]

theorem bitVec0_eq_zero (x : BitVec 0) : x = 0#0 := Subsingleton.elim _ _

theorem setWidth_zero_setWidth {w : Nat} (x : BitVec w) :
    (x.setWidth 0).setWidth w = 0#w := by
  rw [bitVec0_eq_zero (x.setWidth 0)]; rfl

theorem signExtend_eq_shl_ashr {n w : Nat} (hn0 : 0 < n) (hnw : n < w) (a : BitVec n) :
    (a.setWidth w <<< (w - n)).sshiftRight (w - n) = a.signExtend w := by
  ext i hi
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi]
  have hmsb : ((a.setWidth w) <<< (w - n)).msb = a.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last]
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hd1 : decide (w - 1 < w) = true := decide_eq_true (by omega)
    have hd2 : decide (w - 1 < w - n) = false := decide_eq_false (by omega)
    have hd3 : decide (n - 1 < w) = true := decide_eq_true (by omega)
    have hcancel : w - 1 - (w - n) = n - 1 := by omega
    simp only [hd1, hd2, hd3, hcancel, Bool.not_false, Bool.true_and]
  by_cases hin : i < n
  · have hltw : w - n + i < w := by omega
    have hnot2 : ¬ (w ≤ i) := by omega
    have hge : ¬ (w - n + i < w - n) := by omega
    have hcancel : w - n + i - (w - n) = i := by omega
    simp [hltw, hnot2, hge, hcancel, hin, hi]
  · have hge : ¬ (w - n + i < w) := by omega
    have hnot2 : ¬ (w ≤ i) := by omega
    simp [hge, hin, hmsb, hnot2]

theorem boolCmp_spec (o : CmpOp) (a b : Bool) :
    (match o with
     | .eq => !(a ^^ b)
     | .ne => a ^^ b
     | .ult | .sgt => !a && b
     | .ule | .sge => !a || b
     | .ugt | .slt => a && !b
     | .uge | .sle => a || !b) = o.evalBool a b := by
  cases o <;> cases a <;> cases b <;> rfl

theorem ternaryLogic_allOnes {w : Nat} (a b c : BitVec w) :
    ternaryLogic a b c 0xff#8 = BitVec.allOnes w := by
  ext i hi
  rw [show (0xff#8 : BitVec 8) = BitVec.allOnes 8 from rfl]
  simp only [← BitVec.getLsbD_eq_getElem, ternaryLogic, BitVec.getLsbD_allOnes, hi, decide_true]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil]
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;>
    simp [hi, ha, hb, hc]

theorem ternaryLogic_zero {w : Nat} (a b c : BitVec w) :
    ternaryLogic a b c 0#8 = 0#w := by
  dsimp only [ternaryLogic]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, BitVec.getLsbD_zero, Bool.false_eq_true, ↓reduceIte]

/-! ## Tuple evaluation and `Wf` single-op combinators -/

@[expose]
noncomputable def valsTup {ts : List Ty} (xs : Tup (Arg Val) ts) : Tup Val ts :=
  xs.map (fun _ a => a.val)

theorem TRel_argRel_weaken' {V₁ V₂ : Ty → Type} {G G' : Ctx V₁ V₂}
    (hG : ∀ p ∈ G, p ∈ G') {ts : List Ty} {as₁ : Tup (Arg V₁) ts} {as₂ : Tup (Arg V₂) ts}
    (h : TRel (ArgRel G) as₁ as₂) : TRel (ArgRel G') as₁ as₂ :=
  TRel.argRel_weaken hG h

theorem sub_trans {α : Type} {G₁ G₂ G₃ : List α}
    (h₁ : ∀ p ∈ G₁, p ∈ G₂) (h₂ : ∀ p ∈ G₂, p ∈ G₃) : ∀ p ∈ G₁, p ∈ G₃ :=
  fun p hp => h₂ p (h₁ p hp)

theorem Wf.let1 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a u : Ty} (code : OpCode [a] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} (hx : ArgRel G a x₁ x₂)
    {k₁ : Arg V₁ u → Expr V₁ L₁ rs} {k₂ : Arg V₂ u → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ y₁ y₂, ArgRel G' u y₁ y₂ → Wf G' D (k₁ y₁) (k₂ y₂)) :
    Wf G D (.let_ (op1 code x₁) fun r => k₁ (.var r.fst))
           (.let_ (op1 code x₂) fun r => k₂ (.var r.fst)) :=
  .let_ (.mk code (.cons hx .nil)) fun r₁ r₂ =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var r₁.fst) (.var r₂.fst) (.var List.mem_cons_self)

theorem Wf.let2 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b u : Ty} (code : OpCode [a, b] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂)
    {k₁ : Arg V₁ u → Expr V₁ L₁ rs} {k₂ : Arg V₂ u → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ r₁ r₂, ArgRel G' u r₁ r₂ → Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D (.let_ (op2 code x₁ y₁) fun r => k₁ (.var r.fst))
           (.let_ (op2 code x₂ y₂) fun r => k₂ (.var r.fst)) :=
  .let_ (.mk code (.cons hx (.cons hy .nil))) fun r₁ r₂ =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var r₁.fst) (.var r₂.fst) (.var List.mem_cons_self)

theorem Wf.let3 {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b c u : Ty} (code : OpCode [a, b, c] [u])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    {z₁ : Arg V₁ c} {z₂ : Arg V₂ c}
    (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂) (hz : ArgRel G c z₁ z₂)
    {k₁ : Arg V₁ u → Expr V₁ L₁ rs} {k₂ : Arg V₂ u → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') → ∀ r₁ r₂, ArgRel G' u r₁ r₂ → Wf G' D (k₁ r₁) (k₂ r₂)) :
    Wf G D (.let_ (op3 code x₁ y₁ z₁) fun r => k₁ (.var r.fst))
           (.let_ (op3 code x₂ y₂ z₂) fun r => k₂ (.var r.fst)) :=
  .let_ (.mk code (.cons hx (.cons hy (.cons hz .nil)))) fun r₁ r₂ =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var r₁.fst) (.var r₂.fst) (.var List.mem_cons_self)

theorem Wf.let2_2res {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b u₁ u₂ : Ty} (code : OpCode [a, b] [u₁, u₂])
    {x₁ : Arg V₁ a} {x₂ : Arg V₂ a} {y₁ : Arg V₁ b} {y₂ : Arg V₂ b}
    (hx : ArgRel G a x₁ x₂) (hy : ArgRel G b y₁ y₂)
    {k₁ : Arg V₁ u₁ → Arg V₁ u₂ → Expr V₁ L₁ rs}
    {k₂ : Arg V₂ u₁ → Arg V₂ u₂ → Expr V₂ L₂ rs}
    (hk : ∀ {G'}, (∀ p ∈ G, p ∈ G') →
      ∀ r1₁ r1₂ r2₁ r2₂, ArgRel G' u₁ r1₁ r1₂ → ArgRel G' u₂ r2₁ r2₂ →
        Wf G' D (k₁ r1₁ r2₁) (k₂ r1₂ r2₂)) :
    Wf G D (.let_ (op2 code x₁ y₁) fun (lo, hi, ()) => k₁ (.var lo) (.var hi))
           (.let_ (op2 code x₂ y₂) fun (lo, hi, ()) => k₂ (.var lo) (.var hi)) :=
  .let_ (.mk code (.cons hx (.cons hy .nil))) fun (lo₁, hi₁, ()) (lo₂, hi₂, ()) =>
    hk (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
      (.var lo₁) (.var lo₂) (.var hi₁) (.var hi₂)
      (.var List.mem_cons_self) (.var (List.mem_cons_of_mem _ List.mem_cons_self))

/-! ## `TFlat.isLegal` context invariants and single-op normal helpers -/

theorem listGet?_append_add {α : Type} : (ext xs : List α) → (k : Nat) →
    listGet? (ext ++ xs) (ext.length + k) = listGet? xs k
  | [], _, _ => by simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: ext, xs, k => by
    rw [List.cons_append, List.length_cons, Nat.succ_add]
    exact listGet?_append_add ext xs k

theorem pushTypes_eq_reverse_append {α : Type} : (xs acc : List α) →
    pushTypes xs acc = xs.reverse ++ acc
  | [], _ => rfl
  | a :: as, acc => by
    dsimp only [pushTypes]
    rw [pushTypes_eq_reverse_append as (a :: acc), List.reverse_cons, List.append_assoc]
    rfl

theorem pushTypes_length {α : Type} (xs acc : List α) :
    (pushTypes xs acc).length = xs.length + acc.length := by
  rw [pushTypes_eq_reverse_append, List.length_append, List.length_reverse]

theorem pushNormal_length (ts : List Ty) (Γ : List (Ty × VarKind)) :
    (pushNormal ts Γ).length = ts.length + Γ.length := by
  dsimp only [pushNormal]
  rw [pushTypes_length, List.length_map]

@[expose]
noncomputable def OpCode.isPackBridge : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .unpair _ _ => true
  | _, _, .mkpair _ _ => true
  | _, _, _ => false

theorem TFlat.isLegal_let_of_normal (target : LegalTarget) (Γ : List (Ty × VarKind))
    (Δ : List (List Ty)) {rs ts : List Ty} (op : Op K ts) (k : TFlat rs)
    (hne : op.code.isPackBridge = false) :
    (TFlat.let_ op k).isLegal target Γ Δ =
      (target.isLegalOp op.code (isUniformImmShift op.code op.args) && target.isLegalSig ts &&
        checkLegalArgs Γ op.args && k.isLegal target (pushNormal ts Γ) Δ) := by
  rcases op with @⟨sig, code, args⟩
  cases code <;> first | rfl | cases hne

@[expose]
def CtxExtends {α : Type} (Γ Γ' : List α) : Prop :=
  ∃ ext : List α, Γ' = ext ++ Γ

theorem CtxExtends.refl {α : Type} (Γ : List α) : CtxExtends Γ Γ := ⟨[], rfl⟩

theorem CtxExtends.trans {α : Type} {Γ₁ Γ₂ Γ₃ : List α}
    (h1 : CtxExtends Γ₁ Γ₂) (h2 : CtxExtends Γ₂ Γ₃) : CtxExtends Γ₁ Γ₃ := by
  rcases h1 with ⟨e1, rfl⟩
  rcases h2 with ⟨e2, rfl⟩
  exact ⟨e2 ++ e1, by simp [List.append_assoc]⟩

theorem CtxExtends.cons {α : Type} (p : α) (Γ : List α) : CtxExtends Γ (p :: Γ) :=
  ⟨[p], rfl⟩

theorem CtxExtends.pushTypes {α : Type} (xs acc : List α) :
    CtxExtends acc (LeanQbe.T.pushTypes xs acc) :=
  ⟨xs.reverse, pushTypes_eq_reverse_append xs acc⟩

theorem CtxExtends.pushNormal (ts : List Ty) (Γ : List (Ty × VarKind)) :
    CtxExtends Γ (LeanQbe.T.pushNormal ts Γ) :=
  CtxExtends.pushTypes _ Γ

@[expose]
def LvlOk (Γ : List (Ty × VarKind)) (t : Ty) (allowed : VarKind → Bool) (lvl : Nat) : Prop :=
  lvl < Γ.length ∧ ∃ k, listGet? Γ (Γ.length - 1 - lvl) = some (t, k) ∧ allowed k = true

abbrev LvlNormal (Γ : List (Ty × VarKind)) (t : Ty) (lvl : Nat) : Prop :=
  LvlOk Γ t (· == .normal) lvl

theorem LvlOk.mono {Γ Γ' : List (Ty × VarKind)} (hExt : CtxExtends Γ Γ')
    {t : Ty} {allowed : VarKind → Bool} {lvl : Nat}
    (h : LvlOk Γ t allowed lvl) : LvlOk Γ' t allowed lvl := by
  rcases hExt with ⟨ext, rfl⟩
  rcases h with ⟨hlt, k, hget, hall⟩
  refine ⟨by rw [List.length_append]; omega, k, ?_, hall⟩
  have heq : (ext ++ Γ).length - 1 - lvl = ext.length + (Γ.length - 1 - lvl) := by
    rw [List.length_append]; omega
  rw [heq, listGet?_append_add]
  exact hget

theorem LvlOk.weaken_pred {Γ : List (Ty × VarKind)} {t : Ty} {p q : VarKind → Bool} {lvl : Nat}
    (hpq : ∀ k, p k = true → q k = true) (h : LvlOk Γ t p lvl) : LvlOk Γ t q lvl := by
  rcases h with ⟨hlt, k, hget, hp⟩
  exact ⟨hlt, k, hget, hpq k hp⟩

theorem LvlOk.checkVarKind {Γ : List (Ty × VarKind)} {t : Ty} {allowed : VarKind → Bool} {lvl : Nat}
    (h : LvlOk Γ t allowed lvl) :
    LeanQbe.T.checkVarKind Γ t allowed (if lvl < Γ.length then Γ.length - 1 - lvl else Γ.length) =
      true := by
  rcases h with ⟨hlt, k, hget, hall⟩
  rw [ite_eq_left hlt]
  dsimp only [LeanQbe.T.checkVarKind]
  rw [hget]; dsimp only
  cases hd : tyDecEq t t with
  | isTrue _ => exact hall
  | isFalse hf => exact absurd rfl hf

theorem LvlNormal.of_head {Γ : List (Ty × VarKind)} {t : Ty} :
    LvlNormal ((t, .normal) :: Γ) t Γ.length := by
  refine ⟨by simp, .normal, ?_, rfl⟩
  have h0 : ((t, .normal) :: Γ).length - 1 - Γ.length = 0 := by simp
  rw [h0]; rfl

theorem LvlOk.of_head {Γ : List (Ty × VarKind)} {t : Ty} {k : VarKind} {allowed : VarKind → Bool}
    (hk : allowed k = true) :
    LvlOk ((t, k) :: Γ) t allowed Γ.length := by
  refine ⟨by simp, k, ?_, hk⟩
  have h0 : ((t, k) :: Γ).length - 1 - Γ.length = 0 := by simp
  rw [h0]; rfl

@[expose]
def ArgNormal (target : LegalTarget) (Γ : List (Ty × VarKind)) (t : Ty) : Arg K t → Prop
  | .var lvl => LvlNormal Γ t lvl ∧ target.isLegalTy t = true
  | .imm _ => target.isLegalTy t = true

theorem ArgNormal.isLegalTy {target : LegalTarget} {Γ : List (Ty × VarKind)} {t : Ty} {a : Arg K t}
    (h : ArgNormal target Γ t a) : target.isLegalTy t = true := by
  cases a with
  | var _ => exact h.2
  | imm _ => exact h

theorem ArgNormal.mono {target : LegalTarget} {Γ Γ' : List (Ty × VarKind)} (hExt : CtxExtends Γ Γ')
    {t : Ty} {a : Arg K t} (h : ArgNormal target Γ t a) : ArgNormal target Γ' t a := by
  cases a with
  | imm _ => exact h
  | var _ => exact ⟨h.1.mono hExt, h.2⟩

theorem ArgNormal.checkLegalArg {target : LegalTarget} {Γ : List (Ty × VarKind)} {t : Ty}
    {a : Arg K t} (h : ArgNormal target Γ t a) :
    LeanQbe.T.checkLegalArg Γ t (idxArg Γ.length a) = true := by
  cases a with
  | imm _ => rfl
  | var _ => exact h.1.checkVarKind

theorem ArgNormal.head (target : LegalTarget) (Γ : List (Ty × VarKind)) {t : Ty}
    (ht : target.isLegalTy t = true) :
    ArgNormal target ((t, .normal) :: Γ) t (.var Γ.length) :=
  ⟨LvlNormal.of_head, ht⟩

theorem ArgNormal.cast {target : LegalTarget} {Γ : List (Ty × VarKind)} {m n : Nat} (h : m = n)
    {x : Arg K (.bits m)} (hx : ArgNormal target Γ (.bits m) x) :
    ArgNormal target Γ (.bits n) (castArgBits h x) := by
  subst h; exact hx

@[expose]
def ArgsNormal (target : LegalTarget) (Γ : List (Ty × VarKind)) :
    {ts : List Ty} → Tup (Arg K) ts → Prop
  | [], () => True
  | _ :: _, (x, xs) => ArgNormal target Γ _ x ∧ ArgsNormal target Γ xs

theorem ArgsNormal.mono {target : LegalTarget} {Γ Γ' : List (Ty × VarKind)}
    (hExt : CtxExtends Γ Γ') :
    {ts : List Ty} → {xs : Tup (Arg K) ts} → ArgsNormal target Γ xs → ArgsNormal target Γ' xs
  | [], (), _ => trivial
  | _ :: _, (_, _), h => ⟨h.1.mono hExt, ArgsNormal.mono hExt h.2⟩

theorem ArgsNormal.isLegalSig {target : LegalTarget} {Γ : List (Ty × VarKind)} :
    {ts : List Ty} → {xs : Tup (Arg K) ts} → ArgsNormal target Γ xs → target.isLegalSig ts = true
  | [], (), _ => rfl
  | _ :: _, (_, _), h => by
    simp only [LegalTarget.isLegalSig, List.all_cons, Bool.and_eq_true]
    exact ⟨h.1.isLegalTy, ArgsNormal.isLegalSig h.2⟩

theorem ArgsNormal.checkLegalArgs {target : LegalTarget} {Γ : List (Ty × VarKind)} :
    {ts : List Ty} → {xs : Tup (Arg K) ts} → ArgsNormal target Γ xs →
      LeanQbe.T.checkLegalArgs Γ (idxArgs Γ.length xs) = true
  | [], (), _ => rfl
  | _ :: _, (_, _), h => by
    change (LeanQbe.T.checkLegalArg Γ _ (idxArg Γ.length _) &&
      LeanQbe.T.checkLegalArgs Γ (idxArgs Γ.length _)) = true
    rw [Bool.and_eq_true]
    exact ⟨h.1.checkLegalArg, ArgsNormal.checkLegalArgs h.2⟩

abbrev IsLegalCont (target : LegalTarget) (Γ : List (Ty × VarKind)) (Δ : List (List Ty))
    {α : Type} {rs : List Ty} (P : List (Ty × VarKind) → α → Prop) (k : α → Expr K KL rs) : Prop :=
  ∀ (Γ' : List (Ty × VarKind)) (x : α),
    CtxExtends Γ Γ' → P Γ' x → (toTFlat (k x) Γ'.length Δ.length).isLegal target Γ' Δ = true

private theorem isUniformImmShift_of_ne_bin1 {as rs : List Ty}
    (code : OpCode as rs) (args : Tup (Arg K) as)
    (h : as.length ≠ 2 ∨ rs.length ≠ 1) :
    isUniformImmShift code args = false := by
  cases code <;> first | rfl | (rcases h with h | h <;> exact False.elim (h rfl))

theorem isLegal_let_op1_normal (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} {t r : Ty} (code : OpCode [t] [r]) (x : Arg K t)
    (k : Tup K [r] → Expr K KL rs)
    (hne : code.isPackBridge = false)
    (hcode : target.isLegalOp code false = true)
    (hx : ArgNormal target Γ t x) (hr : target.isLegalTy r = true)
    (hk : (toTFlat (k (Γ.length, ())) ((r, .normal) :: Γ).length Δ.length).isLegal target
      ((r, .normal) :: Γ) Δ = true) :
    (toTFlat (.let_ (op1 code x) k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  change (TFlat.let_ { sig := [t], code := code, args := (idxArg Γ.length x, ()) }
    (toTFlat (k (Γ.length, ())) (Γ.length + [r].length) Δ.length)).isLegal target Γ Δ = true
  rw [TFlat.isLegal_let_of_normal target Γ Δ _ _ hne]
  have hunif : isUniformImmShift code (idxArg Γ.length x, ()) = false :=
    isUniformImmShift_of_ne_bin1 code _ (Or.inl fun h => by cases h)
  have hchk : checkLegalArgs Γ (ts := [t]) (idxArg Γ.length x, ()) = true :=
    ArgsNormal.checkLegalArgs (target := target) (ts := [t]) (xs := (x, ())) ⟨hx, trivial⟩
  simp only [hunif, hcode, LegalTarget.isLegalSig, List.all_cons, List.all_nil, hr, Bool.and_true,
    hchk, Bool.true_and]
  have hlen : ((r, .normal) :: Γ).length = Γ.length + [r].length := by simp
  rw [pushNormal, pushTypes_eq_reverse_append]
  simpa [hlen] using hk

theorem isLegal_let_op2_normal (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} {t₁ t₂ r : Ty} (code : OpCode [t₁, t₂] [r])
    (x : Arg K t₁) (y : Arg K t₂) (k : Tup K [r] → Expr K KL rs)
    (hne : code.isPackBridge = false)
    (hcode : target.isLegalOp code
      (isUniformImmShift code (idxArg Γ.length x, idxArg Γ.length y, ())) = true)
    (hx : ArgNormal target Γ t₁ x) (hy : ArgNormal target Γ t₂ y) (hr : target.isLegalTy r = true)
    (hk : (toTFlat (k (Γ.length, ())) ((r, .normal) :: Γ).length Δ.length).isLegal target
      ((r, .normal) :: Γ) Δ = true) :
    (toTFlat (.let_ (op2 code x y) k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  let op : Op K [r] :=
    { sig := [t₁, t₂], code := code, args := (idxArg Γ.length x, idxArg Γ.length y, ()) }
  change (TFlat.let_ op
    (toTFlat (k (Γ.length, ())) (Γ.length + [r].length) Δ.length)).isLegal target Γ Δ = true
  rw [TFlat.isLegal_let_of_normal target Γ Δ op _ hne]
  have hchk : checkLegalArgs Γ (ts := [t₁, t₂]) (idxArg Γ.length x, idxArg Γ.length y, ()) = true :=
    ArgsNormal.checkLegalArgs (target := target) (ts := [t₁, t₂]) (xs := (x, y, ()))
      ⟨hx, hy, trivial⟩
  simp only [op, hcode, LegalTarget.isLegalSig, List.all_cons, List.all_nil, hr, Bool.and_true,
    hchk, Bool.true_and]
  have hlen : ((r, .normal) :: Γ).length = Γ.length + [r].length := by simp
  rw [pushNormal, pushTypes_eq_reverse_append]
  simpa [hlen] using hk

theorem isLegal_let_op3_normal (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} {t₁ t₂ t₃ r : Ty} (code : OpCode [t₁, t₂, t₃] [r])
    (x : Arg K t₁) (y : Arg K t₂) (z : Arg K t₃) (k : Tup K [r] → Expr K KL rs)
    (hne : code.isPackBridge = false)
    (hcode : target.isLegalOp code false = true)
    (hx : ArgNormal target Γ t₁ x) (hy : ArgNormal target Γ t₂ y) (hz : ArgNormal target Γ t₃ z)
    (hr : target.isLegalTy r = true)
    (hk : (toTFlat (k (Γ.length, ())) ((r, .normal) :: Γ).length Δ.length).isLegal target
      ((r, .normal) :: Γ) Δ = true) :
    (toTFlat (.let_ (op3 code x y z) k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  let op : Op K [r] :=
    { sig := [t₁, t₂, t₃], code := code,
      args := (idxArg Γ.length x, idxArg Γ.length y, idxArg Γ.length z, ()) }
  change (TFlat.let_ op
    (toTFlat (k (Γ.length, ())) (Γ.length + [r].length) Δ.length)).isLegal target Γ Δ = true
  rw [TFlat.isLegal_let_of_normal target Γ Δ op _ hne]
  have hunif : isUniformImmShift code op.args = false :=
    isUniformImmShift_of_ne_bin1 code _ (Or.inl fun h => by cases h)
  have hchk : checkLegalArgs Γ op.args = true :=
    ArgsNormal.checkLegalArgs (target := target) (ts := [t₁, t₂, t₃]) (xs := (x, y, z, ()))
      ⟨hx, hy, hz, trivial⟩
  simp only [op, hunif, hcode, LegalTarget.isLegalSig, List.all_cons, List.all_nil, hr,
    Bool.and_true, hchk, Bool.true_and]
  have hlen : ((r, .normal) :: Γ).length = Γ.length + [r].length := by simp
  rw [pushNormal, pushTypes_eq_reverse_append]
  simpa [hlen] using hk

theorem isLegal_let_op2_2res (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} {t₁ t₂ r₁ r₂ : Ty}
    (code : OpCode [t₁, t₂] [r₁, r₂]) (x : Arg K t₁) (y : Arg K t₂)
    (k : Tup K [r₁, r₂] → Expr K KL rs)
    (hne : code.isPackBridge = false)
    (hcode : target.isLegalOp code false = true)
    (hx : ArgNormal target Γ t₁ x) (hy : ArgNormal target Γ t₂ y)
    (hr₁ : target.isLegalTy r₁ = true) (hr₂ : target.isLegalTy r₂ = true)
    (hk : (toTFlat (k (Γ.length, Γ.length + 1, ()))
      (pushNormal [r₁, r₂] Γ).length Δ.length).isLegal target (pushNormal [r₁, r₂] Γ) Δ = true) :
    (toTFlat (.let_ (op2 code x y) k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  let op : Op K [r₁, r₂] :=
    { sig := [t₁, t₂], code := code, args := (idxArg Γ.length x, idxArg Γ.length y, ()) }
  change (TFlat.let_ op
    (toTFlat (k (Γ.length, Γ.length + 1, ())) (Γ.length + [r₁, r₂].length) Δ.length)).isLegal
      target Γ Δ = true
  rw [TFlat.isLegal_let_of_normal target Γ Δ op _ hne]
  have hunif : isUniformImmShift code op.args = false :=
    isUniformImmShift_of_ne_bin1 code _ (Or.inr fun h => by cases h)
  have hchk : checkLegalArgs Γ op.args = true :=
    ArgsNormal.checkLegalArgs (target := target) (ts := [t₁, t₂]) (xs := (x, y, ()))
      ⟨hx, hy, trivial⟩
  simp only [op, hunif, hcode, LegalTarget.isLegalSig, List.all_cons, List.all_nil, hr₁, hr₂,
    Bool.and_true, hchk, Bool.true_and]
  have hlen : (pushNormal [r₁, r₂] Γ).length = Γ.length + [r₁, r₂].length := by
    rw [pushNormal_length, Nat.add_comm]
  rw [← hlen]
  exact hk

theorem isLegal_let_op3_2res (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} {t₁ t₂ t₃ r₁ r₂ : Ty}
    (code : OpCode [t₁, t₂, t₃] [r₁, r₂]) (x : Arg K t₁) (y : Arg K t₂) (z : Arg K t₃)
    (k : Tup K [r₁, r₂] → Expr K KL rs)
    (hne : code.isPackBridge = false)
    (hcode : target.isLegalOp code false = true)
    (hx : ArgNormal target Γ t₁ x) (hy : ArgNormal target Γ t₂ y) (hz : ArgNormal target Γ t₃ z)
    (hr₁ : target.isLegalTy r₁ = true) (hr₂ : target.isLegalTy r₂ = true)
    (hk : (toTFlat (k (Γ.length, Γ.length + 1, ()))
      (pushNormal [r₁, r₂] Γ).length Δ.length).isLegal target (pushNormal [r₁, r₂] Γ) Δ = true) :
    (toTFlat (.let_ (op3 code x y z) k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  let op : Op K [r₁, r₂] :=
    { sig := [t₁, t₂, t₃], code := code,
      args := (idxArg Γ.length x, idxArg Γ.length y, idxArg Γ.length z, ()) }
  change (TFlat.let_ op
    (toTFlat (k (Γ.length, Γ.length + 1, ())) (Γ.length + [r₁, r₂].length) Δ.length)).isLegal
      target Γ Δ = true
  rw [TFlat.isLegal_let_of_normal target Γ Δ op _ hne]
  have hunif : isUniformImmShift code op.args = false :=
    isUniformImmShift_of_ne_bin1 code _ (Or.inl fun h => by cases h)
  have hchk : checkLegalArgs Γ op.args = true :=
    ArgsNormal.checkLegalArgs (target := target) (ts := [t₁, t₂, t₃]) (xs := (x, y, z, ()))
      ⟨hx, hy, hz, trivial⟩
  simp only [op, hunif, hcode, LegalTarget.isLegalSig, List.all_cons, List.all_nil, hr₁, hr₂,
    Bool.and_true, hchk, Bool.true_and]
  have hlen : (pushNormal [r₁, r₂] Γ).length = Γ.length + [r₁, r₂].length := by
    rw [pushNormal_length, Nat.add_comm]
  rw [← hlen]
  exact hk

/-- Partition predicate splitting `OpCode` cases across Part 1 (`copy`..`smulw`) and Part 2. -/
@[expose] noncomputable def isLegalOpPart2 : {as rs : List Ty} → OpCode as rs → Bool
  | _, _, .udiv _ | _, _, .sdiv _ | _, _, .urem _ | _, _, .srem _
  | _, _, .udiv0 _ | _, _, .sdiv0 _ | _, _, .urem0 _ | _, _, .srem0 _
  | _, _, .mkpair _ _ | _, _, .unpair _ _
  | _, _, .bitcast _ _ _ | _, _, .shufd _ _ | _, _, .shufb _
  | _, _, .alignr _ _ | _, _, .blendw _ _ | _, _, .sha256rnds2
  | _, _, .sha256msg1 | _, _, .sha256msg2
  | _, _, .pcmpMask _ _ | _, _, .vmovemask _ | _, _, .splat _ _
  | _, _, .insertLane _ _ _ | _, _, .extractLane _ _ _
  | _, _, .perm128 _ _ | _, _, .permd _ _
  | _, _, .fadd _ | _, _, .fsub _
  | _, _, .fmul _ | _, _, .fdiv _ | _, _, .ffma _ | _, _, .fsqrt _
  | _, _, .fneg _ | _, _, .fabs _ | _, _, .fcmp _ _ _ _
  | _, _, .fptoui _ _ | _, _, .fptosi _ _ | _, _, .uitofp _ _
  | _, _, .sitofp _ _ | _, _, .fcvt _ _ | _, _, .vfcvt _ _ | _, _, .prefetch _ => true
  | _, _, _ => false

theorem supportsTy_mask (target : LegalTarget) : ∀ (t : Ty), target.supportsTy t.mask = true
  | .bool | .bits _ | .float _ => rfl
  | .pair a b => by
      dsimp only [Ty.mask, LegalTarget.supportsTy]
      rw [supportsTy_mask target a, supportsTy_mask target b]; rfl

theorem legalBlocks_get (target : LegalTarget) {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {allowTables allowCallInd : Bool} :
    {sig : List (List Ty)} → (bs : Blocks (LVar target V) (LLab target L) rs sig) →
    {ts : List Ty} → (i : Member ts sig) → (xs : Tup V (target.legalSig ts)) →
    (legalBlocks target bs allowTables allowCallInd).get (Member.map target.legalSig i) xs =
      legalExpr target (bs.get i (splitParams target ts xs)) allowTables allowCallInd
  | _ :: _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .cons _ bs, _, .there i, xs => legalBlocks_get target bs i xs

private theorem and_eq_true_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true a b |>.mp h

mutual
theorem TFlat.supportsSourceTables_of_supportsSource (target : LegalTarget) {rs : List Ty} :
    ∀ (tf : TFlat rs), tf.supportsSource target = true → tf.supportsSourceTables target = true
  | .let_ _ k, h => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr ⟨h1, k.supportsSourceTables_of_supportsSource target h2⟩
  | .roAddr _ k, h => k.supportsSourceTables_of_supportsSource target h
  | .fnAddr _ _, h => by cases h
  | .load _ _ k, h => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr ⟨h1, k.supportsSourceTables_of_supportsSource target h2⟩
  | .store _ _ k, h => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr ⟨h1, k.supportsSourceTables_of_supportsSource target h2⟩
  | .call _ _ _ k _, h => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr ⟨h1, k.supportsSourceTables_of_supportsSource target h2⟩
  | .callTable _ _ _ _ _, h => by cases h
  | .callInd _ _ _ _, h => by cases h
  | .stackalloc _ _ _ body k, h => by
    obtain ⟨h12, h3⟩ := and_eq_true_elim h
    obtain ⟨h1, h2⟩ := and_eq_true_elim h12
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr ⟨h1, body.supportsSourceTables_of_supportsSource target h2⟩,
       k.supportsSourceTables_of_supportsSource target h3⟩
  | .jnz _ t e, h => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨t.supportsSourceTables_of_supportsSource target h1,
       e.supportsSourceTables_of_supportsSource target h2⟩
  | .jump _ _, h | .ret _, h | .exit _ _, h => h
  | .hlt, _ => rfl
  | .group bodies k, h => by
    obtain ⟨h12, h3⟩ := and_eq_true_elim h
    obtain ⟨h1, h2⟩ := and_eq_true_elim h12
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr ⟨h1, bodies.supportsSourceTables_of_supportsSource target h2⟩,
       k.supportsSourceTables_of_supportsSource target h3⟩

theorem TBlocks.supportsSourceTables_of_supportsSource (target : LegalTarget) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
      bs.supportsSource target = true → bs.supportsSourceTables target = true
  | _, .nil, _ => rfl
  | _, .cons b bs, h => by
    obtain ⟨h12, h3⟩ := and_eq_true_elim h
    obtain ⟨h1, h2⟩ := and_eq_true_elim h12
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr ⟨h1, b.supportsSourceTables_of_supportsSource target h2⟩,
       bs.supportsSourceTables_of_supportsSource target h3⟩
end

theorem Func.supportsSourceTables_of_supportsSource (target : LegalTarget) {as rs : List Ty}
    {f : Func as rs} (h : f.supportsSource target = true) :
    f.supportsSourceTables target = true := by
  obtain ⟨h1, h2⟩ := and_eq_true_elim h
  exact Bool.and_eq_true _ _ |>.mpr ⟨h1, TFlat.supportsSourceTables_of_supportsSource target _ h2⟩

mutual
theorem TFlat.supportsSourceGen_of_supportsSourceTables (target : LegalTarget)
    (allowTables allowCallInd : Bool) {rs : List Ty} :
    ∀ (tf : TFlat rs), tf.supportsSourceTables target = true →
      (allowTables = true → tf.supportsSourceGen target allowTables allowCallInd = true)
  | .let_ _ k, h, hat => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨h1, k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩
  | .roAddr _ k, h, hat =>
    k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h hat
  | .fnAddr _ _, h, _ => by cases h
  | .load _ _ k, h, hat => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨h1, k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩
  | .store _ _ k, h, hat => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨h1, k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩
  | .call _ _ _ k _, h, hat => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨h1, k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩
  | .callTable _ _ _ _ k, h, hat => by
    subst hat
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    change (true && _ && _ && _ &&
      k.supportsSourceGen target true allowCallInd) = true
    rw [Bool.true_and]
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨h1, k.supportsSourceGen_of_supportsSourceTables target true allowCallInd h2 rfl⟩
  | .callInd _ _ _ _, h, _ => by cases h
  | .stackalloc _ _ _ body k, h, hat => by
    obtain ⟨h12, h3⟩ := and_eq_true_elim h
    obtain ⟨h1, h2⟩ := and_eq_true_elim h12
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr
        ⟨h1, body.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩,
       k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h3 hat⟩
  | .jnz _ t e, h, hat => by
    obtain ⟨h1, h2⟩ := and_eq_true_elim h
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨t.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h1 hat,
       e.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩
  | .jump _ _, h, _ | .ret _, h, _ | .exit _ _, h, _ => h
  | .hlt, _, _ => rfl
  | .group bodies k, h, hat => by
    obtain ⟨h12, h3⟩ := and_eq_true_elim h
    obtain ⟨h1, h2⟩ := and_eq_true_elim h12
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr
        ⟨h1,
         bodies.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩,
       k.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h3 hat⟩

theorem TBlocks.supportsSourceGen_of_supportsSourceTables (target : LegalTarget)
    (allowTables allowCallInd : Bool) {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
      bs.supportsSourceTables target = true →
      (allowTables = true → bs.supportsSourceGen target allowTables allowCallInd = true)
  | _, .nil, _, _ => rfl
  | _, .cons b bs, h, hat => by
    obtain ⟨h12, h3⟩ := and_eq_true_elim h
    obtain ⟨h1, h2⟩ := and_eq_true_elim h12
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨Bool.and_eq_true _ _ |>.mpr
        ⟨h1, b.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h2 hat⟩,
       bs.supportsSourceGen_of_supportsSourceTables target allowTables allowCallInd h3 hat⟩
end

theorem Func.supportsSourceGen_of_supportsSourceTables (target : LegalTarget)
    (allowCallInd : Bool) {as rs : List Ty} {f : Func as rs}
    (h : f.supportsSourceTables target = true) :
    f.supportsSourceGen target true allowCallInd = true := by
  obtain ⟨h1, h2⟩ := and_eq_true_elim h
  exact Bool.and_eq_true _ _ |>.mpr
    ⟨h1, TFlat.supportsSourceGen_of_supportsSourceTables target true allowCallInd _ h2 rfl⟩

/-! ### Polymorphic `TRel` head/tail projections (avoids nested dependent `TRel.casesOn` bloat) -/

theorem trel_cons_elim {α : Type} {F G : α → Type} {R : (a : α) → F a → G a → Prop}
    {t : α} {ts : List α} {xs : Tup F (t :: ts)} {ys : Tup G (t :: ts)}
    (h : TRel R xs ys) : R t xs.1 ys.1 ∧ TRel R xs.2 ys.2 := by
  cases h with | cons h1 h2 => exact ⟨h1, h2⟩

theorem trel1 {α : Type} {F G : α → Type} {R : (a : α) → F a → G a → Prop}
    {t0 : α} {ts : List α} {xs : Tup F (t0 :: ts)} {ys : Tup G (t0 :: ts)}
    (h : TRel R xs ys) : R t0 xs.1 ys.1 :=
  (trel_cons_elim h).1

theorem trel2 {α : Type} {F G : α → Type} {R : (a : α) → F a → G a → Prop}
    {t0 t1 : α} {ts : List α} {xs : Tup F (t0 :: t1 :: ts)} {ys : Tup G (t0 :: t1 :: ts)}
    (h : TRel R xs ys) : R t0 xs.1 ys.1 ∧ R t1 xs.2.1 ys.2.1 :=
  let c0 := trel_cons_elim h
  ⟨c0.1, (trel_cons_elim c0.2).1⟩

theorem trel3 {α : Type} {F G : α → Type} {R : (a : α) → F a → G a → Prop}
    {t0 t1 t2 : α} {ts : List α}
    {xs : Tup F (t0 :: t1 :: t2 :: ts)} {ys : Tup G (t0 :: t1 :: t2 :: ts)}
    (h : TRel R xs ys) : R t0 xs.1 ys.1 ∧ R t1 xs.2.1 ys.2.1 ∧ R t2 xs.2.2.1 ys.2.2.1 :=
  let c0 := trel_cons_elim h
  let c1 := trel_cons_elim c0.2
  ⟨c0.1, c1.1, (trel_cons_elim c1.2).1⟩

theorem trel4 {α : Type} {F G : α → Type} {R : (a : α) → F a → G a → Prop}
    {t0 t1 t2 t3 : α} {ts : List α}
    {xs : Tup F (t0 :: t1 :: t2 :: t3 :: ts)} {ys : Tup G (t0 :: t1 :: t2 :: t3 :: ts)}
    (h : TRel R xs ys) :
    R t0 xs.1 ys.1 ∧ R t1 xs.2.1 ys.2.1 ∧ R t2 xs.2.2.1 ys.2.2.1 ∧ R t3 xs.2.2.2.1 ys.2.2.2.1 :=
  let c0 := trel_cons_elim h
  let c1 := trel_cons_elim c0.2
  let c2 := trel_cons_elim c1.2
  ⟨c0.1, c1.1, c2.1, (trel_cons_elim c2.2).1⟩

end LeanQbe.T
