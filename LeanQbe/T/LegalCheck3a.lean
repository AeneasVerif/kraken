module

public import LeanQbe.T.LegalCheck2

/-!
# Target legality proofs for `LeanQbe.T.Legal` (Part 3: `legalOp_isLegal`, `Func.legal_isLegal`)

Proves `legalOp_isLegal`, `legalExpr_isLegal_wf`, `Func.legal_isLegal`, and `Fn.legal_isLegal`.
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalIsLegal

public theorem ArgRel_single {target : LegalTarget} {G : Ctx K (LVar target K)} {t : Ty}
    {x : Tup (Arg K) [t]} {y : Tup (Arg (LVar target K)) [t]}
    (h : TRel (ArgRel G) x y) : ArgRel G t x.1 y.1 := by
  rcases x with ⟨a₁, ⟨⟩⟩; rcases y with ⟨a₂, ⟨⟩⟩; cases h with | cons h1 _ => exact h1

public theorem ArgRel_pair {target : LegalTarget} {G : Ctx K (LVar target K)} {t₁ t₂ : Ty}
    {x : Tup (Arg K) [t₁, t₂]} {y : Tup (Arg (LVar target K)) [t₁, t₂]}
    (h : TRel (ArgRel G) x y) : ArgRel G t₁ x.1 y.1 ∧ ArgRel G t₂ x.2.1 y.2.1 := by
  rcases x with ⟨a₁, b₁, ⟨⟩⟩; rcases y with ⟨a₂, b₂, ⟨⟩⟩
  cases h with | cons h1 h2 => cases h2 with | cons h3 _ => exact ⟨h1, h3⟩

public theorem ArgRel_triple {target : LegalTarget} {G : Ctx K (LVar target K)} {t₁ t₂ t₃ : Ty}
    {x : Tup (Arg K) [t₁, t₂, t₃]} {y : Tup (Arg (LVar target K)) [t₁, t₂, t₃]}
    (h : TRel (ArgRel G) x y) :
    ArgRel G t₁ x.1 y.1 ∧ ArgRel G t₂ x.2.1 y.2.1 ∧ ArgRel G t₃ x.2.2.1 y.2.2.1 := by
  rcases x with ⟨a₁, b₁, c₁, ⟨⟩⟩; rcases y with ⟨a₂, b₂, c₂, ⟨⟩⟩
  cases h with | cons h1 h2 => cases h2 with | cons h3 h4 => cases h4 with | cons h5 _ =>
    exact ⟨h1, h3, h5⟩

public theorem not_hasFloat_pair {a b : Ty} (h : (!(Ty.pair a b).hasFloat) = true) :
    (!a.hasFloat) = true ∧ (!b.hasFloat) = true := by
  cases ha : a.hasFloat <;> cases hb : b.hasFloat <;> simp [Ty.hasFloat, ha, hb] at h ⊢

private theorem dite_pred {α : Type} {p : Prop} [Decidable p] {t : p → α} {e : ¬p → α}
    {P : α → Prop} (ht : ∀ h, P (t h)) (he : ∀ h, P (e h)) : P (dite p t e) := by
  by_cases h : p
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h

private theorem dite_isLegal {target : LegalTarget} {Γ : List (Ty × VarKind)} {Δ : List (List Ty)}
    {rs : List Ty} {p : Prop} [Decidable p] {t : p → Expr K KL rs} {e : ¬p → Expr K KL rs}
    (ht : ∀ h, (toTFlat (t h) Γ.length Δ.length).isLegal target Γ Δ = true)
    (he : ∀ h, (toTFlat (e h) Γ.length Δ.length).isLegal target Γ Δ = true) :
    (toTFlat (dite p t e) Γ.length Δ.length).isLegal target Γ Δ = true :=
  dite_pred (P := fun x => (toTFlat x Γ.length Δ.length).isLegal target Γ Δ = true) ht he

private theorem isLegalTy_bits {target : LegalTarget} {w : Nat} (hw : w ∈ target.bitWidths) :
    target.isLegalTy (.bits w) = true :=
  decide_eq_true hw

private theorem isLegalTy_float {target : LegalTarget} {f : Fmt} (hf : f ∈ target.floatFmts) :
    target.isLegalTy (.float f) = true :=
  decide_eq_true hf

private theorem isLegalOp_of_bool {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a : Bool} (ha : a = true) (h : target.isLegalOp op u = a) :
    target.isLegalOp op u = true :=
  h.trans ha

private theorem isLegalOp_of_and2 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b : Bool} (ha : a = true) (hb : b = true)
    (h : target.isLegalOp op u = (a && b)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb]; rfl

private theorem isLegalOp_of_and3 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true)
    (h : target.isLegalOp op u = (a && b && c)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb, hc]; rfl

private theorem isLegalOp_of_and4 {target : LegalTarget} {as rs : List Ty}
    {op : OpCode as rs} {u a b c d : Bool} (ha : a = true) (hb : b = true) (hc : c = true)
    (hd : d = true) (h : target.isLegalOp op u = (a && b && c && d)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb, hc, hd]; rfl

/-- Lift a single-result `legalOp_isLegal` continuation to an `ArgsNormal` obligation. -/
public theorem legalOp_isLegal_cont1 (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} (nv₁ : Nat) {u : Ty}
    (k' : Tup (LVar target K) [u] → Expr K KL rs)
    (hk' : IsLegalCont target Γ Δ
      (fun Γ' res =>
      ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels [u] nv₁) res) →
      ArgsNormal target Γ' v₂) k') :
    IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) (fun r => k' (r, ())) := by
  intro Γ' r hExt hr
  exact hk' Γ' (r, ()) hExt fun t v₂ ⟨v₁, hm⟩ => by
    simp only [Tup.levels_cons, Tup.levels_nil, Tup.zip] at hm
    rcases List.mem_cons.1 hm with ⟨rfl, rfl, rfl⟩ | hm'
    · exact hr
    · cases hm'

/-- Lift a two-result `legalOp_isLegal` continuation to `ArgsNormal` obligations. -/
public theorem legalOp_isLegal_cont2 (target : LegalTarget) {Γ : List (Ty × VarKind)}
    {Δ : List (List Ty)} {rs : List Ty} (nv₁ : Nat) {u₁ u₂ : Ty}
    (k' : Tup (LVar target K) [u₁, u₂] → Expr K KL rs)
    (hk' : IsLegalCont target Γ Δ
      (fun Γ' res =>
      ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels [u₁, u₂] nv₁) res) →
      ArgsNormal target Γ' v₂) k') :
    ∀ (Γ' : List (Ty × VarKind)) (r₁ : LVar target K u₁) (r₂ : LVar target K u₂),
      CtxExtends Γ Γ' → ArgsNormal target Γ' r₁ → ArgsNormal target Γ' r₂ →
      (toTFlat (k' (r₁, r₂, ())) Γ'.length Δ.length).isLegal target Γ' Δ = true := by
  intro Γ' r₁ r₂ hExt hr₁ hr₂
  exact hk' Γ' (r₁, r₂, ()) hExt fun t v₂ ⟨v₁, hm⟩ => by
    simp only [Tup.levels_cons, Tup.levels_nil, Tup.zip] at hm
    rcases List.mem_cons.1 hm with ⟨rfl, rfl, rfl⟩ | hm'
    · exact hr₁
    · rcases List.mem_cons.1 hm' with ⟨rfl, rfl, rfl⟩ | hm''
      · exact hr₂
      · cases hm''

private theorem legalOp_prefetch_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)}
    {LG : Ctx K (LVar target K)} (hc : CLegal target Γ LG) (h : PrefetchHint)
    {args₁ : Tup (Arg K) [i64]} {args₂ : Tup (Arg (LVar target K)) [i64]}
    (hargs : TRel (ArgRel LG) args₁ args₂) (hsupp : target.supportsTy i64 = true) (nv₁ : Nat)
    {k : Tup (LVar target K) [] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ
      (fun Γ' res =>
      ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels [] nv₁) res) → ArgsNormal target Γ' v₂) k) :
    (toTFlat (legalOp target (Op.mk (.prefetch h) args₂) k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  have h64 := valid_mem64 hv
  rcases args₂ with ⟨a, ⟨⟩⟩
  have ha := (legalArg_isNormal hc hsupp (ArgRel_single hargs)).1
  have hw64 : target.widenWidth 64 = 64 := widenWidth_eq_self_of_mem target h64
  have ha64 : ArgNormal target Γ i64 (castArgBits hw64 (legalArg target a).1) :=
    ArgNormal.cast hw64 ha
  dsimp only [legalOp, legalOpPrefetch]
  rw [dite_eq_left hw64]
  change (TFlat.let_ (Op.mk (.prefetch h)
      (idxArg Γ.length (castArgBits hw64 (legalArg target a).1), ()))
    (toTFlat (k ()) (Γ.length + [].length) Δ.length)).isLegal target Γ Δ = true
  rw [TFlat.isLegal_let_of_normal target Γ Δ _ _ rfl]
  have hchk : checkLegalArgs Γ (ts := [i64])
      (idxArg Γ.length (castArgBits hw64 (legalArg target a).1), ()) = true :=
    ArgsNormal.checkLegalArgs (target := target) (ts := [i64])
      (xs := (castArgBits hw64 (legalArg target a).1, ())) ⟨ha64, trivial⟩
  have hop : target.isLegalOp (.prefetch h)
      (isUniformImmShift (.prefetch h)
        (idxArg Γ.length (castArgBits hw64 (legalArg target a).1), ())) = true :=
    isLegalOp_of_bool (decide_eq_true h64) rfl
  have hk' := hk Γ () (CtxExtends.refl Γ) (fun _ _ ⟨_, hm⟩ => by cases hm)
  change (target.isLegalOp (.prefetch h) _ && true &&
    checkLegalArgs Γ (ts := [i64]) _ &&
    (toTFlat (k ()) Γ.length Δ.length).isLegal target Γ Δ) = true
  rw [hop, hchk, hk']; rfl

private theorem legalOp_bits2_cont_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty}
    {Γ : List (Ty × VarKind)} {n : Nat}
    (hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true)
    (code : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n)])
    (hnp : code.isPackBridge = false) (hcode : ∀ u, target.isLegalOp code u = true)
    (a' b' : Arg K (.bits (target.widenWidth n)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth n)) a')
    (hb : ArgNormal target Γ (.bits (target.widenWidth n)) b')
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (.let_ ⟨code, (a', b', ())⟩ fun (r, _) => k (rTy ▸ (.var r, ())))
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  cases rTy
  refine isLegal_let_op2_normal target code a' b' _ hnp (hcode _) ha hb hlegW ?_
  exact hk _ (.var Γ.length, ()) (CtxExtends.cons _ _) ⟨ArgNormal.head target Γ hlegW, trivial⟩

private theorem legalOp_sdiv_widen_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty}
    {Γ : List (Ty × VarKind)} {n : Nat} (hw : target.widenWidth n ∈ target.bitWidths)
    (hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true)
    (code : OpCode [.bits (target.widenWidth n), .bits (target.widenWidth n)]
      [.bits (target.widenWidth n)])
    (hnp : code.isPackBridge = false) (hcode : ∀ u, target.isLegalOp code u = true)
    (a' b' : Arg K (.bits (target.widenWidth n)))
    (ha : ArgNormal target Γ (.bits (target.widenWidth n)) a')
    (hb : ArgNormal target Γ (.bits (target.widenWidth n)) b')
    (k : LVar target K (.bits n) → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k)
    (rTy : LVar target K (.bits n) = (Arg K (.bits (target.widenWidth n)) × Unit) := rfl) :
    (toTFlat (emitSextToW n (target.widenWidth n) a' fun sa =>
        emitSextToW n (target.widenWidth n) b' fun sb =>
        .let_ ⟨code, (sa, sb, ())⟩ fun (r, _) =>
        emitMaskToN n (target.widenWidth n) (.var r) fun rm => k (rTy ▸ (rm, ())))
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  cases rTy
  refine emitSextToW_isLegal target hw a' ha fun Γ1 sa hExt1 hsa => ?_
  refine emitSextToW_isLegal target hw b' (hb.mono hExt1) fun Γ2 sb hExt2 hsb => ?_
  refine isLegal_let_op2_normal target code sa sb _ hnp (hcode _) (hsa.mono hExt2) hsb hlegW ?_
  let Γ3 := (.bits (target.widenWidth n), VarKind.normal) :: Γ2
  refine emitMaskToN_isLegal target hw (.var Γ2.length) (ArgNormal.head target Γ2 hlegW)
    fun Γ4 rm hExt4 hrm => ?_
  exact hk Γ4 (rm, ())
    (((hExt1.trans hExt2).trans (CtxExtends.cons _ _)).trans hExt4) ⟨hrm, trivial⟩

private theorem legalOp_sha256_tail_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true)
    {Γ0 Γ1 : List (Ty × VarKind)} (hPre : CtxExtends Γ0 Γ1)
    (h64 : 64 ∈ target.bitWidths) (h32 : 32 ∈ target.bitWidths)
    (hv4 : target.supportsTy v4i32 = true)
    (r0 r1 r2 r3 : Arg K i32)
    (hr0 : ArgNormal target Γ1 i32 r0) (hr1 : ArgNormal target Γ1 i32 r1)
    (hr2 : ArgNormal target Γ1 i32 r2) (hr3 : ArgNormal target Γ1 i32 r3)
    (k : LVar target K v4i32 → Expr K KL rs)
    (hk : IsLegalCont target Γ0 Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
        unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
        packLeavesToLegal target v4i32 fres fun res => k res)
      Γ1.length Δ.length).isLegal target Γ1 Δ = true := by
  refine dwords4ToWords2_isLegal target h32 h64 r0 r1 r2 r3 hr0 hr1 hr2 hr3
    fun Γ8 w0 w1 h8 hw0 hw1 => ?_
  refine unpackWords64ToLeaves_isLegal target hv [w0, w1]
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption)
    0 v4i32 hv4 fun Γ9 fres h9 hfres => ?_
  exact packLeavesToLegal_isLegal target v4i32 fres hfres fun Γ10 res h10 hres =>
    hk Γ10 res ((hPre.trans h8).trans (h9.trans h10)) hres

private theorem legalOp_sha256_pair_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true)
    {Γ : List (Ty × VarKind)} (h64 : 64 ∈ target.bitWidths)
    (hv4 : target.supportsTy v4i32 = true) (h32 : 32 ∈ target.bitWidths)
    (code : OpCode [v4i32, v4i32] [v4i32]) (hnp : code.isPackBridge = false)
    (hsuppOp : target.keepsPacked v4i32 = true →
      target.vecIntOpSupported code v4i32 false = true →
      ∀ u, target.isLegalOp code u = true)
    (a b : Arg (LVar target K) v4i32)
    (ha : ArgsNormal target Γ (legalArg target a))
    (hb : ArgsNormal target Γ (legalArg target b))
    (sc : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 →
      Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 →
      (Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs) → Expr K KL rs)
    (hsc : ∀ (Γ6 : List (Ty × VarKind)) (a0 a1 a2 a3 b0 b1 b2 b3 : Arg K i32),
      ArgNormal target Γ6 i32 a0 → ArgNormal target Γ6 i32 a1 →
      ArgNormal target Γ6 i32 a2 → ArgNormal target Γ6 i32 a3 →
      ArgNormal target Γ6 i32 b0 → ArgNormal target Γ6 i32 b1 →
      ArgNormal target Γ6 i32 b2 → ArgNormal target Γ6 i32 b3 →
      ∀ cont,
        (∀ Γ7 r0 r1 r2 r3, CtxExtends Γ6 Γ7 →
          ArgNormal target Γ7 i32 r0 → ArgNormal target Γ7 i32 r1 →
          ArgNormal target Γ7 i32 r2 → ArgNormal target Γ7 i32 r3 →
          (toTFlat (cont r0 r1 r2 r3) Γ7.length Δ.length).isLegal target Γ7 Δ = true) →
        (toTFlat (sc a0 a1 a2 a3 b0 b1 b2 b3 cont) Γ6.length Δ.length).isLegal target Γ6 Δ =
          true)
    (k : LVar target K v4i32 → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat
      (if h : target.keepsPacked v4i32 && target.vecIntOpSupported code v4i32 false then
        .let_ ⟨code,
            (cast (by simp [LegalTarget.legalTys, (Bool.and_eq_true _ _).mp h |>.1])
              (legalArg target a) : Tup (Arg K) [v4i32]).1,
            (cast (by simp [LegalTarget.legalTys, (Bool.and_eq_true _ _).mp h |>.1])
              (legalArg target b) : Tup (Arg K) [v4i32]).1, ()⟩
          fun (r, _) =>
            k (cast (by simp [LVar, LegalTarget.legalTys, (Bool.and_eq_true _ _).mp h |>.1])
              (Arg.var r, ()))
      else
        splitLegalToLeaves target v4i32 (legalArg target a) fun fa =>
        splitLegalToLeaves target v4i32 (legalArg target b) fun fb =>
        packLeavesToWords64 target v4i32 fa fun wa =>
        packLeavesToWords64 target v4i32 fb fun wb =>
        words2ToDwords4 (wa.getD 0 (.imm 0#64)) (wa.getD 1 (.imm 0#64)) fun a0 a1 a2 a3 =>
        words2ToDwords4 (wb.getD 0 (.imm 0#64)) (wb.getD 1 (.imm 0#64)) fun b0 b1 b2 b3 =>
        sc a0 a1 a2 a3 b0 b1 b2 b3 fun r0 r1 r2 r3 =>
        dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
        unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
        packLeavesToLegal target v4i32 fres fun res => k res)
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  refine dite_isLegal (fun hp => ?_) (fun _ => ?_)
  · have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _).mp hp |>.1
    have hsup : target.vecIntOpSupported code v4i32 false = true :=
      (Bool.and_eq_true _ _).mp hp |>.2
    have hl : target.legalTys v4i32 = [v4i32] := by simp [LegalTarget.legalTys, hkp]
    refine isLegal_let_op2_normal target code _ _ _ hnp (hsuppOp hkp hsup _)
      (ArgsNormal_cast_eq _ hl ha).1 (ArgsNormal_cast_eq _ hl hb).1 hkp ?_
    exact hk _ _ (CtxExtends.cons _ _)
      (ArgsNormal_cast_eq _ hl.symm ⟨ArgNormal.head target Γ hkp, trivial⟩)
  · refine splitLegalToLeaves_isLegal target v4i32 (legalArg target a) ha fun Γ1 fa h1 hfa => ?_
    refine splitLegalToLeaves_isLegal target v4i32 (legalArg target b) (hb.mono h1)
      fun Γ2 fb h2 hfb => ?_
    refine packLeavesToWords64_isLegal target hv v4i32 hv4 fa (hfa.mono h2) fun Γ3 wa h3 hwa => ?_
    refine packLeavesToWords64_isLegal target hv v4i32 hv4 fb (hfb.mono h3) fun Γ4 wb h4 hwb => ?_
    have h14 := (h1.trans h2).trans (h3.trans h4)
    refine words2ToDwords4_isLegal target h32 h64 _ _
      (ArgNormal_getD_i64 target h64 wa (fun x hx => (hwa x hx).mono h4) 0)
      (ArgNormal_getD_i64 target h64 wa (fun x hx => (hwa x hx).mono h4) 1)
      fun Γ5 a0 a1 a2 a3 h5 ha0 ha1 ha2 ha3 => ?_
    refine words2ToDwords4_isLegal target h32 h64 _ _
      (ArgNormal_getD_i64 target h64 wb (fun x hx => (hwb x hx).mono h5) 0)
      (ArgNormal_getD_i64 target h64 wb (fun x hx => (hwb x hx).mono h5) 1)
      fun Γ6 b0 b1 b2 b3 h6 hb0 hb1 hb2 hb3 => ?_
    refine hsc Γ6 a0 a1 a2 a3 b0 b1 b2 b3 (ha0.mono h6) (ha1.mono h6) (ha2.mono h6) (ha3.mono h6)
      hb0 hb1 hb2 hb3 _ fun Γ7 r0 r1 r2 r3 h7 hr0 hr1 hr2 hr3 => ?_
    exact legalOp_sha256_tail_isLegal target hv ((h14.trans (h5.trans h6)).trans h7) h64 h32 hv4
      r0 r1 r2 r3 hr0 hr1 hr2 hr3 k hk

private theorem legalOp_udiv0rem0_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) (isRem : Bool) (n : Nat)
    {args₁ : Tup (Arg K) [.bits n, .bits n]} {args₂ : Tup (Arg (LVar target K)) [.bits n, .bits n]}
    (hargs : TRel (ArgRel LG) args₁ args₂) (hsupp : target.supportsTy (.bits n) = true)
    (nv₁ : Nat) {k : Tup (LVar target K) [.bits n] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ
      (fun Γ' res => ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels [Ty.bits n] nv₁) res) →
        ArgsNormal target Γ' v₂) k) :
    (toTFlat (legalOpUDiv0Rem0 target isRem n args₂ k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  have hcont1 := @legalOp_isLegal_cont1 target Γ Δ rs nv₁
  rcases args₂ with ⟨a, b, ⟨⟩⟩
  have ha := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1).1
  have hb := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2).1
  have hw := widenWidth_mem_of_supports hsupp
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
  dsimp only [legalOpUDiv0Rem0]
  by_cases hn0 : (n == 0) = true
  · simp only [hn0, ↓reduceIte]
    exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    cases isRem <;>
      exact legalOp_bits2_cont_isLegal target hlegW _ rfl
        (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
        (legalArg target a).1 (legalArg target b).1 ha hb _ (hcont1 k hk)

private theorem legalOp_sdiv0rem0_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) (isRem : Bool) (n : Nat)
    {args₁ : Tup (Arg K) [.bits n, .bits n]} {args₂ : Tup (Arg (LVar target K)) [.bits n, .bits n]}
    (hargs : TRel (ArgRel LG) args₁ args₂) (hsupp : target.supportsTy (.bits n) = true)
    (nv₁ : Nat) {k : Tup (LVar target K) [.bits n] → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ
      (fun Γ' res => ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels [Ty.bits n] nv₁) res) →
        ArgsNormal target Γ' v₂) k) :
    (toTFlat (legalOpSDiv0Rem0 target isRem n args₂ k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  have hcont1 := @legalOp_isLegal_cont1 target Γ Δ rs nv₁
  rcases args₂ with ⟨a, b, ⟨⟩⟩
  have ha := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).1).1
  have hb := (legalArg_isNormal hc hsupp (ArgRel_pair hargs).2).1
  have hw := widenWidth_mem_of_supports hsupp
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
  dsimp only [legalOpSDiv0Rem0]
  by_cases hn0 : (n == 0) = true
  · simp only [hn0, ↓reduceIte]
    exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
  · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases hnw : (n == target.widenWidth n) = true
    · simp only [hnw, ↓reduceIte]
      cases isRem <;>
        exact legalOp_bits2_cont_isLegal target hlegW _ rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (legalArg target a).1 (legalArg target b).1 ha hb _ (hcont1 k hk)
    · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
      cases isRem <;>
        exact legalOp_sdiv_widen_isLegal target hw hlegW _ rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          (legalArg target a).1 (legalArg target b).1 ha hb _ (hcont1 k hk)

private theorem combineLegalPair_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} (a b : Ty)
    (la : Tup (Arg K) (target.legalTys a)) (lb : Tup (Arg K) (target.legalTys b))
    (hla : ArgsNormal target Γ la) (hlb : ArgsNormal target Γ lb)
    {k : Tup (Arg K) (target.legalTys (.pair a b)) → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (combineLegalPair target a b la lb k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  dsimp only [combineLegalPair]; split
  · exact splitLegalToLeaves_isLegal target a la hla fun Γ1 fa h1 hfa =>
      splitLegalToLeaves_isLegal target b lb (hlb.mono h1) fun Γ2 fb h2 hfb =>
        packLeavesToLegal_isLegal target (.pair a b) (tupAppend fa fb)
          (ArgsNormal_tupAppend (hfa.mono h2) hfb) fun Γ3 res h3 hres =>
            hk Γ3 res ((h1.trans h2).trans h3) hres
  · next h =>
    have hf := Bool.eq_false_iff.mpr h
    exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend hla hlb))

private theorem splitLegalPair_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} (a b : Ty)
    (lp : Tup (Arg K) (target.legalTys (.pair a b)))
    (hlp : ArgsNormal target Γ lp)
    {k : Tup (Arg K) (target.legalTys a) → Tup (Arg K) (target.legalTys b) → Expr K KL rs}
    (hk : ∀ Γ' la lb, CtxExtends Γ Γ' → ArgsNormal target Γ' la → ArgsNormal target Γ' lb →
      (toTFlat (k la lb) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    (toTFlat (splitLegalPair target a b lp k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  dsimp only [splitLegalPair]; split
  · refine splitLegalToLeaves_isLegal target (.pair a b) lp hlp fun Γ1 fab h1 hfab => ?_
    obtain ⟨hfa, hfb⟩ := ArgsNormal_tupSplit hfab
    refine packLeavesToLegal_isLegal target a _ hfa fun Γ2 la h2 hla => ?_
    exact packLeavesToLegal_isLegal target b _ (hfb.mono h2) fun Γ3 lb h3 hlb =>
      hk Γ3 la lb ((h1.trans h2).trans h3) (hla.mono h3) hlb
  · next h =>
    have hf := Bool.eq_false_iff.mpr h
    obtain ⟨hla, hlb⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hlp)
    exact hk Γ _ _ (CtxExtends.refl Γ) hla hlb

private theorem legalPcmpMaskBits_finish_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} (o : CmpOp) (n : Nat)
    (hw : target.widenWidth n ∈ target.bitWidths) (hwpos : 0 < target.widenWidth n)
    (x y : Arg K (.bits (target.widenWidth n)))
    (hx : ArgNormal target Γ (.bits (target.widenWidth n)) x)
    (hy : ArgNormal target Γ (.bits (target.widenWidth n)) y)
    (cont : Arg K (.bits (target.widenWidth n)) → Expr K KL rs)
    (hcont : IsLegalCont target Γ Δ
      (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth n)) r) cont) :
    (toTFlat
      (.let_ (op2 (.cmp o (.bits (target.widenWidth n))) x y) fun (c, ()) =>
       .let_ (op3 (.select (.bits (target.widenWidth n))) (.var c)
         (.imm ((BitVec.allOnes n).setWidth (target.widenWidth n)))
         (.imm 0#(target.widenWidth n))) fun (r, ()) => cont (.var r))
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := by
    simpa [LegalTarget.isLegalTy] using hw
  refine isLegal_let_op2_normal target _ x y _ rfl
    (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) hx hy rfl ?_
  let Γ1 := (.bool, VarKind.normal) :: Γ
  refine isLegal_let_op3_normal target (.select (.bits (target.widenWidth n)))
    (.var Γ.length) (.imm _) (.imm _) _ rfl
    (isLegalOp_of_bool (decide_eq_true hw) rfl)
    (ArgNormal.head target Γ rfl) hlegW hlegW hlegW ?_
  exact hcont _ (.var Γ1.length) ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _))
    (ArgNormal.head target Γ1 hlegW)

private theorem legalPcmpMaskBits_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) (o : CmpOp) (n : Nat)
    (hP : target.supportsTy (.bits n) = true)
    {Γ : List (Ty × VarKind)} (x y : Arg K (.bits (target.widenWidth n)))
    (cont : Arg K (.bits (target.widenWidth n)) → Expr K KL rs)
    (hx : ArgNormal target Γ (.bits (target.widenWidth n)) x)
    (hy : ArgNormal target Γ (.bits (target.widenWidth n)) y)
    (hcont : IsLegalCont target Γ Δ
      (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth n)) r) cont) :
    (toTFlat (legalPcmpMaskBits target o n x y cont) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  have hw := widenWidth_mem_of_supports hP
  have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
  have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := by
    simpa [LegalTarget.isLegalTy] using hw
  dsimp only [legalPcmpMaskBits]
  by_cases hn0 : (n == 0) = true
  · rw [ite_eq_left hn0]; exact hcont Γ (.imm _) (CtxExtends.refl Γ) hlegW
  · rw [ite_eq_right hn0]
    by_cases hnw : (n == target.widenWidth n) = true
    · rw [ite_eq_left hnw]
      exact legalPcmpMaskBits_finish_isLegal target o n hw hwpos x y hx hy cont hcont
    · rw [ite_eq_right hnw]
      cases o <;> first
        | (rw [ite_eq_right Bool.false_ne_true]
           exact legalPcmpMaskBits_finish_isLegal target _ n hw hwpos x y hx hy cont hcont)
        | (rw [ite_eq_left rfl]
           refine emitSextToW_isLegal target (n := n) hw x hx fun Γ1 sa h1 hsa => ?_
           refine emitSextToW_isLegal target (n := n) hw y (hy.mono h1) fun Γ2 sb h2 hsb => ?_
           exact legalPcmpMaskBits_finish_isLegal target _ n hw hwpos sa sb (hsa.mono h2) hsb cont
             fun Γ3 r h3 hr => hcont Γ3 r ((h1.trans h2).trans h3) hr)

private theorem legalCollectMsbs_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (h64 : 64 ∈ target.bitWidths) (hw64 : target.widenWidth 64 = 64) :
    ∀ (u : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy u = true →
      (xs : Tup (Arg K) (target.legalTys u)) → ArgsNormal target Γ xs →
      {cont : Arg K (.bits (target.widenWidth 64)) → Expr K KL rs} →
      IsLegalCont target Γ Δ
        (fun Γ' r => ArgNormal target Γ' (.bits (target.widenWidth 64)) r) cont →
      (toTFlat (legalCollectMsbs target hw64 u xs cont) Γ.length Δ.length).isLegal
        target Γ Δ = true
  | .bool, Γ, _, _, _, cont, hcont => by
    have hleg64 : target.isLegalTy (.bits (target.widenWidth 64)) = true := by
      simpa [LegalTarget.isLegalTy, hw64] using h64
    exact hcont Γ (.imm _) (CtxExtends.refl Γ) hleg64
  | .float _, Γ, _, _, _, cont, hcont => by
    have hleg64 : target.isLegalTy (.bits (target.widenWidth 64)) = true := by
      simpa [LegalTarget.isLegalTy, hw64] using h64
    exact hcont Γ (.imm _) (CtxExtends.refl Γ) hleg64
  | .bits n, Γ, hu, (x, ()), hxs, cont, hcont => by
    have hleg64 : target.isLegalTy (.bits (target.widenWidth 64)) = true := by
      simpa [LegalTarget.isLegalTy, hw64] using h64
    have hw := widenWidth_mem_of_supports hu
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := by
      simpa [LegalTarget.isLegalTy] using hw
    dsimp only [legalCollectMsbs]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]; exact hcont Γ (.imm _) (CtxExtends.refl Γ) hleg64
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      refine isLegal_let_op2_normal target (.lshr (.bits (target.widenWidth n))) x (.imm _) _ rfl
        (isLegalOp_of_bool (decide_eq_true hw) rfl) hxs.1 hlegW hlegW ?_
      let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ
      refine isLegal_let_op2_normal target (.and (.bits (target.widenWidth n)))
        (.var Γ.length) (.imm _) _ rfl (isLegalOp_of_bool (decide_eq_true hw) rfl)
        (ArgNormal.head target Γ hlegW) hlegW hlegW ?_
      let Γ2 := (.bits (target.widenWidth n), VarKind.normal) :: Γ1
      have hExt2 : CtxExtends Γ Γ2 := (CtxExtends.cons _ _).trans (CtxExtends.cons _ _)
      have hb1 : ArgNormal target Γ2 (.bits (target.widenWidth n)) (.var Γ1.length) :=
        ArgNormal.head target Γ1 hlegW
      by_cases heq : target.widenWidth n = 64
      · simp only [dite_eq_left heq]
        exact hcont Γ2 _ hExt2 (ArgNormal.cast (heq.trans hw64.symm) hb1)
      · simp only [dite_eq_right heq]
        by_cases hlt : target.widenWidth n < 64
        · simp only [hlt, ↓reduceIte]
          have hlegI64 : target.isLegalTy i64 = true := by simpa [LegalTarget.isLegalTy] using h64
          refine isLegal_let_op1_normal target (.zext (target.widenWidth n) 64)
            (.var Γ1.length) _ rfl
            (isLegalOp_of_and3 (decide_eq_true hw) (decide_eq_true h64) (decide_eq_true hlt) rfl)
            hb1 hlegI64 ?_
          exact hcont _ _ (hExt2.trans (CtxExtends.cons _ _))
            (ArgNormal.cast hw64.symm (ArgNormal.head target Γ2 hlegI64))
        · simp only [hlt, ↓reduceIte]
          exact hcont Γ2 (.imm _) hExt2 hleg64
  | .pair u1 u2, Γ, hu, xs, hxs, cont, hcont => by
    have ⟨hu1, hu2⟩ := (Bool.and_eq_true _ _).mp hu
    have hw64m : target.widenWidth 64 ∈ target.bitWidths := by simpa [hw64] using h64
    have hleg64 : target.isLegalTy (.bits (target.widenWidth 64)) = true := by
      simpa [LegalTarget.isLegalTy] using hw64m
    have hjoin : ∀ {Γ0 : List (Ty × VarKind)} (hExt0 : CtxExtends Γ Γ0)
        (x1 : Tup (Arg K) (target.legalTys u1)) (x2 : Tup (Arg K) (target.legalTys u2)),
        ArgsNormal target Γ0 x1 → ArgsNormal target Γ0 x2 →
        (toTFlat
          (legalCollectMsbs target hw64 u1 x1 fun m1 =>
           legalCollectMsbs target hw64 u2 x2 fun m2 =>
           .let_ (op2 (.shl (.bits (target.widenWidth 64))) m2
             (.imm (BitVec.ofNat (target.widenWidth 64) (leafCount u1)))) fun (m2s, ()) =>
           .let_ (op2 (.or (.bits (target.widenWidth 64))) m1 (.var m2s)) fun (res, ()) =>
             cont (.var res))
          Γ0.length Δ.length).isLegal target Γ0 Δ = true := by
      intro Γ0 hExt0 x1 x2 hx1 hx2
      refine legalCollectMsbs_isLegal target h64 hw64 u1 hu1 x1 hx1 fun Γ1 m1 h1 hm1 => ?_
      refine legalCollectMsbs_isLegal target h64 hw64 u2 hu2 x2 (hx2.mono h1)
        fun Γ2 m2 h2 hm2 => ?_
      refine isLegal_let_op2_normal target (.shl (.bits (target.widenWidth 64))) m2 (.imm _) _ rfl
        (isLegalOp_of_bool (decide_eq_true hw64m) rfl) hm2 hleg64 hleg64 ?_
      let Γ3 := (.bits (target.widenWidth 64), VarKind.normal) :: Γ2
      refine isLegal_let_op2_normal target (.or (.bits (target.widenWidth 64)))
        m1 (.var Γ2.length) _ rfl (isLegalOp_of_bool (decide_eq_true hw64m) rfl)
        ((hm1.mono h2).mono (CtxExtends.cons _ _)) (ArgNormal.head target Γ2 hleg64) hleg64 ?_
      exact hcont _ (.var Γ3.length)
        (((hExt0.trans (h1.trans h2)).trans (CtxExtends.cons _ _)).trans (CtxExtends.cons _ _))
        (ArgNormal.head target Γ3 hleg64)
    dsimp only [legalCollectMsbs]
    split
    · next hkp =>
      by_cases hcond : (decide (64 ∈ target.bitWidths) && isPosBitsTree (.pair u1 u2) &&
          decide (leafCount (.pair u1 u2) ≤ 64) &&
          target.vecIntOpSupported (.vmovemask (.pair u1 u2)) (.pair u1 u2) false) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hlegI64 : target.isLegalTy i64 = true := by simpa [LegalTarget.isLegalTy] using h64
        refine isLegal_let_op1_normal target (.vmovemask (.pair u1 u2))
          (packedToTup hkp xs).1 _ rfl
          (isLegalOp_of_and4 (Bool.and_eq_true _ _ |>.mpr ⟨hkp, decide_eq_true h64⟩)
            hcond.1.1.2 (decide_eq_true hcond.1.2) hcond.2 rfl)
          (ArgsNormal_packedToTup hkp hxs).1 hlegI64 ?_
        exact hcont _ _ (CtxExtends.cons _ _)
          (ArgNormal.cast hw64.symm (ArgNormal.head target Γ hlegI64))
      · simp only [Bool.eq_false_iff.mpr hcond, Bool.false_eq_true, ↓reduceIte]
        exact splitLegalPair_isLegal target u1 u2 xs hxs fun Γ0 x1 x2 h0 hx1 hx2 =>
          hjoin h0 x1 x2 hx1 hx2
    · next hnp =>
      have hf := Bool.eq_false_iff.mpr hnp
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hxs)
      exact hjoin (CtxExtends.refl Γ) _ _ hx1 hx2

private theorem legalSplat_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (s : Ty) :
    ∀ (v : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy v = true →
      (xs : Tup (Arg K) (target.legalTys s)) → ArgsNormal target Γ xs →
      {k : Tup (Arg K) (target.legalTys v) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalSplat target s xs v k) Γ.length Δ.length).isLegal target Γ Δ = true
  | .bool, Γ, hv, xs, hxs, k, hk => by
    dsimp only [legalSplat]; split
    · next h => cases Ty.beq_iff_eq.mp h; exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm .bool hv default)
  | .bits n, Γ, hv, xs, hxs, k, hk => by
    dsimp only [legalSplat]; split
    · next h => cases Ty.beq_iff_eq.mp h; exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm (.bits n) hv default)
  | .float f, Γ, hv, xs, hxs, k, hk => by
    dsimp only [legalSplat]; split
    · next h => cases Ty.beq_iff_eq.mp h; exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm (.float f) hv default)
  | .pair a b, Γ, hv, xs, hxs, k, hk => by
    have ⟨hva, hvb⟩ := (Bool.and_eq_true _ _).mp hv
    have hrec : (toTFlat
        (legalSplat target s xs a fun ra =>
         legalSplat target s xs b fun rb =>
         combineLegalPair target a b ra rb k) Γ.length Δ.length).isLegal target Γ Δ = true :=
      legalSplat_isLegal target s a hva xs hxs fun Γ1 ra h1 hra =>
        legalSplat_isLegal target s b hvb xs (hxs.mono h1) fun Γ2 rb h2 hrb =>
          combineLegalPair_isLegal target a b ra rb (hra.mono h2) hrb fun Γ3 res h3 hres =>
            hk Γ3 res ((h1.trans h2).trans h3) hres
    dsimp only [legalSplat]; split
    · next h => cases Ty.beq_iff_eq.mp h; exact hk Γ xs (CtxExtends.refl Γ) hxs
    · by_cases hnone : (factorLanes s (.pair a b)).isNone = true
      · simp only [hnone, ↓reduceIte]
        exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm (.pair a b) hv default)
      · have hsome : (factorLanes s (.pair a b)).isSome = true := by
          cases hfl : factorLanes s (.pair a b) <;> simp_all
        simp only [Bool.eq_false_iff.mpr hnone, Bool.false_eq_true, ↓reduceIte]
        split
        · next hkp =>
          split
          · next hs =>
            by_cases hvec :
                target.vecIntOpSupported (.splat s (.pair a b)) (.pair a b) false = true
            · simp only [hvec, ↓reduceIte]
              have hls := target.nativeTy_legalTys hs
              refine isLegal_let_op1_normal target (.splat s (.pair a b)) _ _ rfl
                (isLegalOp_of_and4 hkp hs hsome hvec rfl)
                (ArgsNormal_cast_eq _ hls hxs).1 hkp ?_
              exact hk _ _ (CtxExtends.cons _ _)
                (ArgsNormal_tupToPacked hkp ⟨ArgNormal.head target Γ hkp, trivial⟩)
            · simp only [Bool.eq_false_iff.mpr hvec, Bool.false_eq_true, ↓reduceIte]
              exact hrec
          · exact hrec
        · exact hrec

private theorem legalExtractLane_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (e : Ty) (heSupp : target.supportsTy e = true) :
    ∀ (v : Ty) (i : Nat) {Γ : List (Ty × VarKind)} (xs : Tup (Arg K) (target.legalTys v)),
      ArgsNormal target Γ xs →
      {k : Tup (Arg K) (target.legalTys e) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalExtractLane target e v i xs k) Γ.length Δ.length).isLegal
        target Γ Δ = true
  | .bool, i, Γ, xs, hxs, k, hk => by
    dsimp only [legalExtractLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
      · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm .bool heSupp default)
    · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm e heSupp default)
  | .bits _, i, Γ, xs, hxs, k, hk => by
    dsimp only [legalExtractLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
      · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm _ heSupp default)
    · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm e heSupp default)
  | .float _, i, Γ, xs, hxs, k, hk => by
    dsimp only [legalExtractLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
      · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm _ heSupp default)
    · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm e heSupp default)
  | .pair a b, i, Γ, xs, hxs, k, hk => by
    dsimp only [legalExtractLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
      · exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm _ heSupp default)
    · next hne =>
      have hneF : e.beq (.pair a b) = false := Bool.eq_false_iff.mpr hne
      cases hfa : factorLanes e a with
      | none =>
        dsimp only
        exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm e heSupp default)
      | some na =>
        cases hfb : factorLanes e b with
        | none =>
          dsimp only
          exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm e heSupp default)
        | some nb =>
          dsimp only
          by_cases hi : i < na + nb
          · simp only [hi, ↓reduceIte]
            have hrec : (toTFlat
                (splitLegalPair target a b xs fun xa xb =>
                 if i < na then legalExtractLane target e a i xa k
                 else legalExtractLane target e b (i - na) xb k)
                Γ.length Δ.length).isLegal target Γ Δ = true :=
              splitLegalPair_isLegal target a b xs hxs fun Γ1 xa xb h1 hxa hxb => by
                by_cases hia : i < na
                · simp only [hia, ↓reduceIte]
                  exact legalExtractLane_isLegal target e heSupp a i xa hxa fun Γ2 r h2 hr =>
                    hk Γ2 r (h1.trans h2) hr
                · simp only [hia, ↓reduceIte]
                  exact legalExtractLane_isLegal target e heSupp b (i - na) xb hxb
                    fun Γ2 r h2 hr => hk Γ2 r (h1.trans h2) hr
            split
            · next hkp =>
              split
              · next he =>
                by_cases hvec : target.vecIntOpSupported
                    (.extractLane (.pair a b) e i) (.pair a b) false = true
                · simp only [hvec, ↓reduceIte]
                  have hle := target.nativeTy_legalTys he
                  have hlegE : target.isLegalTy e = true := ((Bool.and_eq_true _ _).mp he).1
                  have hfl : factorLanes e (.pair a b) = some (na + nb) := by
                    show (if e.beq (.pair a b) then some 1
                      else match factorLanes e a, factorLanes e b with
                        | some na, some nb => some (na + nb) | _, _ => none) = _
                    rw [hneF, hfa, hfb]; rfl
                  refine isLegal_let_op1_normal target (.extractLane (.pair a b) e i)
                    (packedToTup hkp xs).1 _ rfl
                    (isLegalOp_of_and4 hkp he (by rw [hfl]; exact decide_eq_true hi :
                      (match factorLanes e (.pair a b) with
                       | some n => decide (i < n) | none => false) = true) hvec rfl)
                    (ArgsNormal_packedToTup hkp hxs).1 hlegE ?_
                  exact hk _ _ (CtxExtends.cons _ _)
                    (ArgsNormal_cast_eq _ hle.symm ⟨ArgNormal.head target Γ hlegE, trivial⟩)
                · simp only [Bool.eq_false_iff.mpr hvec, Bool.false_eq_true, ↓reduceIte]
                  exact hrec
              · exact hrec
            · exact hrec
          · simp only [hi, ↓reduceIte]
            exact hk Γ _ (CtxExtends.refl Γ) (ArgsNormal_encodeImm e heSupp default)

private theorem legalInsertLane_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (e : Ty) :
    ∀ (v : Ty) (i : Nat) {Γ : List (Ty × VarKind)}
      (ys : Tup (Arg K) (target.legalTys e)) (xs : Tup (Arg K) (target.legalTys v)),
      ArgsNormal target Γ ys → ArgsNormal target Γ xs →
      {k : Tup (Arg K) (target.legalTys v) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalInsertLane target e ys v i xs k) Γ.length Δ.length).isLegal
        target Γ Δ = true
  | .bool, i, Γ, ys, xs, hys, hxs, k, hk => by
    dsimp only [legalInsertLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ ys (CtxExtends.refl Γ) hys
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ xs (CtxExtends.refl Γ) hxs
  | .bits _, i, Γ, ys, xs, hys, hxs, k, hk => by
    dsimp only [legalInsertLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ ys (CtxExtends.refl Γ) hys
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ xs (CtxExtends.refl Γ) hxs
  | .float _, i, Γ, ys, xs, hys, hxs, k, hk => by
    dsimp only [legalInsertLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ ys (CtxExtends.refl Γ) hys
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ xs (CtxExtends.refl Γ) hxs
  | .pair a b, i, Γ, ys, xs, hys, hxs, k, hk => by
    dsimp only [legalInsertLane]; split
    · next h =>
      cases Ty.beq_iff_eq.mp h; split
      · exact hk Γ ys (CtxExtends.refl Γ) hys
      · exact hk Γ xs (CtxExtends.refl Γ) hxs
    · next hne =>
      have hneF : e.beq (.pair a b) = false := Bool.eq_false_iff.mpr hne
      cases hfa : factorLanes e a with
      | none => dsimp only; exact hk Γ xs (CtxExtends.refl Γ) hxs
      | some na =>
        cases hfb : factorLanes e b with
        | none => dsimp only; exact hk Γ xs (CtxExtends.refl Γ) hxs
        | some nb =>
          dsimp only
          by_cases hi : i < na + nb
          · simp only [hi, ↓reduceIte]
            have hrec : (toTFlat
                (splitLegalPair target a b xs fun xa xb =>
                 if i < na then
                   legalInsertLane target e ys a i xa fun xa' =>
                     combineLegalPair target a b xa' xb k
                 else
                   legalInsertLane target e ys b (i - na) xb fun xb' =>
                     combineLegalPair target a b xa xb' k)
                Γ.length Δ.length).isLegal target Γ Δ = true :=
              splitLegalPair_isLegal target a b xs hxs fun Γ1 xa xb h1 hxa hxb => by
                by_cases hia : i < na
                · simp only [hia, ↓reduceIte]
                  exact legalInsertLane_isLegal target e a i ys xa (hys.mono h1) hxa
                    fun Γ2 xa' h2 hxa' =>
                      combineLegalPair_isLegal target a b xa' xb hxa' (hxb.mono h2)
                        fun Γ3 res h3 hres => hk Γ3 res ((h1.trans h2).trans h3) hres
                · simp only [hia, ↓reduceIte]
                  exact legalInsertLane_isLegal target e b (i - na) ys xb (hys.mono h1) hxb
                    fun Γ2 xb' h2 hxb' =>
                      combineLegalPair_isLegal target a b xa xb' (hxa.mono h2) hxb'
                        fun Γ3 res h3 hres => hk Γ3 res ((h1.trans h2).trans h3) hres
            split
            · next hkp =>
              split
              · next he =>
                by_cases hvec : target.vecIntOpSupported
                    (.insertLane (.pair a b) e i) (.pair a b) false = true
                · simp only [hvec, ↓reduceIte]
                  have hle := target.nativeTy_legalTys he
                  have hfl : factorLanes e (.pair a b) = some (na + nb) := by
                    show (if e.beq (.pair a b) then some 1
                      else match factorLanes e a, factorLanes e b with
                        | some na, some nb => some (na + nb) | _, _ => none) = _
                    rw [hneF, hfa, hfb]; rfl
                  refine isLegal_let_op2_normal target (.insertLane (.pair a b) e i)
                    (packedToTup hkp xs).1 _ _ rfl
                    (isLegalOp_of_and4 hkp he (by rw [hfl]; exact decide_eq_true hi :
                      (match factorLanes e (.pair a b) with
                       | some n => decide (i < n) | none => false) = true) hvec rfl)
                    (ArgsNormal_packedToTup hkp hxs).1 (ArgsNormal_cast_eq _ hle hys).1 hkp ?_
                  exact hk _ _ (CtxExtends.cons _ _)
                    (ArgsNormal_tupToPacked hkp ⟨ArgNormal.head target Γ hkp, trivial⟩)
                · simp only [Bool.eq_false_iff.mpr hvec, Bool.false_eq_true, ↓reduceIte]
                  exact hrec
              · exact hrec
            · exact hrec
          · simp only [hi, ↓reduceIte]; exact hk Γ xs (CtxExtends.refl Γ) hxs

private theorem ArgsNormal_perm128HalfTup {target : LegalTarget} {Γ : List (Ty × VarKind)}
    {a : Ty} {x0 x1 y0 y1 z : Tup (Arg K) (target.legalTys a)}
    (hx0 : ArgsNormal target Γ x0) (hx1 : ArgsNormal target Γ x1)
    (hy0 : ArgsNormal target Γ y0) (hy1 : ArgsNormal target Γ y1)
    (hz : ArgsNormal target Γ z) (ctl : Nat) (zb : Bool) :
    ArgsNormal target Γ (perm128HalfTup x0 x1 y0 y1 z ctl zb) := by
  dsimp only [perm128HalfTup]; split
  · exact hz
  · split <;> assumption

private theorem legalPerm128_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} (imm : BitVec 8) (t : Ty)
    (ht : target.supportsTy t = true)
    (xs ys : Tup (Arg K) (target.legalTys t))
    (hxs : ArgsNormal target Γ xs) (hys : ArgsNormal target Γ ys)
    {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (legalPerm128 target imm t xs ys k) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  cases t with
  | bool | bits _ | float _ => exact hk Γ xs (CtxExtends.refl Γ) hxs
  | pair a b =>
    have ⟨hta, _⟩ := (Bool.and_eq_true _ _).mp ht
    dsimp only [legalPerm128]; split
    · next h =>
      have hab := Ty.beq_iff_eq.mp h
      subst hab
      by_cases ha : (a.size == 128) = true
      · simp only [ha, ↓reduceDIte]
        have hsplit : (toTFlat
            (splitLegalPair target a a xs fun x0 x1 =>
             splitLegalPair target a a ys fun y0 y1 =>
             let z := encodeImm target a (ofBits a (0#128 |>.cast (of_decide_eq_true ha).symm))
             combineLegalPair target a a
               (perm128HalfTup x0 x1 y0 y1 z (imm.toNat % 4) (imm.getLsbD 3))
               (perm128HalfTup x0 x1 y0 y1 z ((imm.toNat / 16) % 4) (imm.getLsbD 7)) k)
            Γ.length Δ.length).isLegal target Γ Δ = true :=
          splitLegalPair_isLegal target a a xs hxs fun Γ1 x0 x1 h1 hx0 hx1 =>
            splitLegalPair_isLegal target a a ys (hys.mono h1) fun Γ2 y0 y1 h2 hy0 hy1 =>
              have hz := ArgsNormal_encodeImm (Γ := Γ2) a hta _
              combineLegalPair_isLegal target a a _ _
                (ArgsNormal_perm128HalfTup (hx0.mono h2) (hx1.mono h2) hy0 hy1 hz _ _)
                (ArgsNormal_perm128HalfTup (hx0.mono h2) (hx1.mono h2) hy0 hy1 hz _ _)
                fun Γ3 res h3 hres => hk Γ3 res ((h1.trans h2).trans h3) hres
        split
        · next hkp =>
          by_cases hvec : target.vecIntOpSupported
              (.perm128 (.pair a a) imm) (.pair a a) false = true
          · simp only [hvec, ↓reduceIte]
            refine isLegal_let_op2_normal target (.perm128 (.pair a a) imm)
              (packedToTup hkp xs).1 (packedToTup hkp ys).1 _ rfl
              (isLegalOp_of_and3 hkp ((Bool.and_eq_true _ _).mpr ⟨h, ha⟩) hvec rfl)
              (ArgsNormal_packedToTup hkp hxs).1 (ArgsNormal_packedToTup hkp hys).1 hkp ?_
            exact hk _ _ (CtxExtends.cons _ _)
              (ArgsNormal_tupToPacked hkp ⟨ArgNormal.head target Γ hkp, trivial⟩)
          · simp only [Bool.eq_false_iff.mpr hvec, Bool.false_eq_true, ↓reduceIte]
            exact hsplit
        · exact hsplit
      · simp only [dite_eq_right ha]; exact hk Γ xs (CtxExtends.refl Γ) hxs
    · exact hk Γ xs (CtxExtends.refl Γ) hxs

private theorem scalarPermdOne_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} {Γ : List (Ty × VarKind)} {w : Nat}
    (hw : w ∈ target.bitWidths) (hwpos : 0 < w)
    (s0 s1 s2 s3 s4 s5 s6 s7 idx : Arg K (.bits w))
    (hs0 : ArgNormal target Γ (.bits w) s0) (hs1 : ArgNormal target Γ (.bits w) s1)
    (hs2 : ArgNormal target Γ (.bits w) s2) (hs3 : ArgNormal target Γ (.bits w) s3)
    (hs4 : ArgNormal target Γ (.bits w) s4) (hs5 : ArgNormal target Γ (.bits w) s5)
    (hs6 : ArgNormal target Γ (.bits w) s6) (hs7 : ArgNormal target Γ (.bits w) s7)
    (hi : ArgNormal target Γ (.bits w) idx)
    (cont : Arg K (.bits w) → Expr K KL rs)
    (hcont : IsLegalCont target Γ Δ (fun Γ' r => ArgNormal target Γ' (.bits w) r) cont) :
    (toTFlat (scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 idx cont) Γ.length Δ.length).isLegal
      target Γ Δ = true := by
  have hlegW : target.isLegalTy (.bits w) = true := by simpa [LegalTarget.isLegalTy] using hw
  have hopAnd : ∀ u, target.isLegalOp (.and (.bits w)) u = true := fun _ =>
    isLegalOp_of_bool (decide_eq_true hw) rfl
  have hopCmp : ∀ h u, target.isLegalOp (.cmp .ne (.bits w) (Ty.bits w).mask h) u = true :=
    fun _ _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl
  have hopSel : target.isLegalOp (.select (.bits w)) false = true :=
    isLegalOp_of_bool (decide_eq_true hw) rfl
  dsimp only [scalarPermdOne]
  refine isLegal_let_op2_normal target _ idx (.imm _) _ rfl (hopAnd _) hi hlegW hlegW ?_
  let Γ1 := (.bits w, VarKind.normal) :: Γ
  have e1 : CtxExtends Γ Γ1 := CtxExtends.cons _ _
  refine isLegal_let_op2_normal target _ (.var Γ.length) (.imm _) _ rfl (hopCmp _ _)
    (ArgNormal.head target Γ hlegW) hlegW rfl ?_
  let Γ2 := (.bool, VarKind.normal) :: Γ1
  have e2 : CtxExtends Γ Γ2 := e1.trans (CtxExtends.cons _ _)
  have hb0 : ArgNormal target Γ2 .bool (.var Γ1.length) := ArgNormal.head target Γ1 rfl
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ1.length) s1 s0 _ rfl hopSel
    hb0 (hs1.mono e2) (hs0.mono e2) hlegW ?_
  let Γ3 := (.bits w, VarKind.normal) :: Γ2
  have e3 : CtxExtends Γ Γ3 := e2.trans (CtxExtends.cons _ _)
  have hp0 : ArgNormal target Γ3 (.bits w) (.var Γ2.length) := ArgNormal.head target Γ2 hlegW
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ1.length) s3 s2 _ rfl hopSel
    (hb0.mono (CtxExtends.cons _ _)) (hs3.mono e3) (hs2.mono e3) hlegW ?_
  let Γ4 := (.bits w, VarKind.normal) :: Γ3
  have e4 : CtxExtends Γ Γ4 := e3.trans (CtxExtends.cons _ _)
  have hp1 : ArgNormal target Γ4 (.bits w) (.var Γ3.length) := ArgNormal.head target Γ3 hlegW
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ1.length) s5 s4 _ rfl hopSel
    ((hb0.mono (CtxExtends.cons _ _)).mono (CtxExtends.cons _ _))
    (hs5.mono e4) (hs4.mono e4) hlegW ?_
  let Γ5 := (.bits w, VarKind.normal) :: Γ4
  have e5 : CtxExtends Γ Γ5 := e4.trans (CtxExtends.cons _ _)
  have hp2 : ArgNormal target Γ5 (.bits w) (.var Γ4.length) := ArgNormal.head target Γ4 hlegW
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ1.length) s7 s6 _ rfl hopSel
    (((hb0.mono (CtxExtends.cons _ _)).mono (CtxExtends.cons _ _)).mono (CtxExtends.cons _ _))
    (hs7.mono e5) (hs6.mono e5) hlegW ?_
  let Γ6 := (.bits w, VarKind.normal) :: Γ5
  have e6 : CtxExtends Γ Γ6 := e5.trans (CtxExtends.cons _ _)
  have hp3 : ArgNormal target Γ6 (.bits w) (.var Γ5.length) := ArgNormal.head target Γ5 hlegW
  refine isLegal_let_op2_normal target _ idx (.imm _) _ rfl (hopAnd _)
    (hi.mono e6) hlegW hlegW ?_
  let Γ7 := (.bits w, VarKind.normal) :: Γ6
  refine isLegal_let_op2_normal target _ (.var Γ6.length) (.imm _) _ rfl (hopCmp _ _)
    (ArgNormal.head target Γ6 hlegW) hlegW rfl ?_
  let Γ8 := (.bool, VarKind.normal) :: Γ7
  have e68 : CtxExtends Γ6 Γ8 := (CtxExtends.cons _ _).trans (CtxExtends.cons _ _)
  have hb1 : ArgNormal target Γ8 .bool (.var Γ7.length) := ArgNormal.head target Γ7 rfl
  have hp0' := (((hp0.mono (CtxExtends.cons _ _)).mono (CtxExtends.cons _ _)).mono
    (CtxExtends.cons _ _)).mono e68
  have hp1' := ((hp1.mono (CtxExtends.cons _ _)).mono (CtxExtends.cons _ _)).mono e68
  have hp2' := (hp2.mono (CtxExtends.cons _ _)).mono e68
  have hp3' := hp3.mono e68
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ7.length)
    (.var Γ3.length) (.var Γ2.length) _ rfl hopSel hb1 hp1' hp0' hlegW ?_
  let Γ9 := (.bits w, VarKind.normal) :: Γ8
  have hq0 : ArgNormal target Γ9 (.bits w) (.var Γ8.length) := ArgNormal.head target Γ8 hlegW
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ7.length)
    (.var Γ5.length) (.var Γ4.length) _ rfl hopSel
    (hb1.mono (CtxExtends.cons _ _))
    (hp3'.mono (CtxExtends.cons _ _)) (hp2'.mono (CtxExtends.cons _ _)) hlegW ?_
  let Γ10 := (.bits w, VarKind.normal) :: Γ9
  have hq1 : ArgNormal target Γ10 (.bits w) (.var Γ9.length) := ArgNormal.head target Γ9 hlegW
  have e10 : CtxExtends Γ Γ10 :=
    ((e6.trans e68).trans (CtxExtends.cons _ _)).trans (CtxExtends.cons _ _)
  refine isLegal_let_op2_normal target _ idx (.imm _) _ rfl (hopAnd _)
    (hi.mono e10) hlegW hlegW ?_
  let Γ11 := (.bits w, VarKind.normal) :: Γ10
  refine isLegal_let_op2_normal target _ (.var Γ10.length) (.imm _) _ rfl
    (hopCmp _ _) (ArgNormal.head target Γ10 hlegW) hlegW rfl ?_
  let Γ12 := (.bool, VarKind.normal) :: Γ11
  have e1012 : CtxExtends Γ10 Γ12 := (CtxExtends.cons _ _).trans (CtxExtends.cons _ _)
  refine isLegal_let_op3_normal target (.select (.bits w)) (.var Γ11.length)
    (.var Γ9.length) (.var Γ8.length) _ rfl hopSel
    (ArgNormal.head target Γ11 rfl) (hq1.mono e1012)
    ((hq0.mono (CtxExtends.cons _ _)).mono e1012) hlegW ?_
  let Γ13 := (.bits w, VarKind.normal) :: Γ12
  exact hcont Γ13 (.var Γ12.length)
    ((e10.trans e1012).trans (CtxExtends.cons _ _)) (ArgNormal.head target Γ12 hlegW)

private theorem legalOpPermd_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) {Γ : List (Ty × VarKind)} (idxTy t : Ty)
    (hsupp : target.supportsTy idxTy = true ∧ target.supportsTy t = true)
    (idxL : Tup (Arg K) (target.legalTys idxTy)) (srcL : Tup (Arg K) (target.legalTys t))
    (hidx : ArgsNormal target Γ idxL) (hsrc : ArgsNormal target Γ srcL)
    (k : LVar target K t → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat
      (if hi : idxTy.beq v8i32 then
         if ht : t.beq v8i32 then
           let hIdx := Ty.beq_iff_eq.mp hi
           let hT := Ty.beq_iff_eq.mp ht
           let idx8 : Tup (Arg K) (target.legalTys v8i32) := hIdx ▸ idxL
           let src8 : Tup (Arg K) (target.legalTys v8i32) := hT ▸ srcL
           if hkp : target.keepsPacked v8i32 then
             if target.vecIntOpSupported (.permd v8i32 v8i32) v8i32 false then
               .let_ (op2 (.permd v8i32 v8i32) (packedToTup hkp idx8).1 (packedToTup hkp src8).1)
                 fun (r, ()) => k (hT.symm ▸ tupToPacked hkp (.var r, ()))
             else
               let w := target.widenWidth 32
               splitLegalToLeaves target v8i32 idx8 fun fi =>
               splitLegalToLeaves target v8i32 src8 fun fs =>
               let (i0, i1, i2, i3, i4, i5, i6, i7, ()) := fi
               let (s0, s1, s2, s3, s4, s5, s6, s7, ()) := fs
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i0 fun r0 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i1 fun r1 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i2 fun r2 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i3 fun r3 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i4 fun r4 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i5 fun r5 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i6 fun r6 =>
               scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i7 fun r7 =>
               packLeavesToLegal target v8i32 (r0, r1, r2, r3, r4, r5, r6, r7, ()) fun res =>
                 k (hT.symm ▸ res)
           else
             let w := target.widenWidth 32
             splitLegalToLeaves target v8i32 idx8 fun fi =>
             splitLegalToLeaves target v8i32 src8 fun fs =>
             let (i0, i1, i2, i3, i4, i5, i6, i7, ()) := fi
             let (s0, s1, s2, s3, s4, s5, s6, s7, ()) := fs
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i0 fun r0 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i1 fun r1 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i2 fun r2 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i3 fun r3 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i4 fun r4 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i5 fun r5 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i6 fun r6 =>
             scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 i7 fun r7 =>
             packLeavesToLegal target v8i32 (r0, r1, r2, r3, r4, r5, r6, r7, ()) fun res =>
               k (hT.symm ▸ res)
         else k srcL
       else k srcL) Γ.length Δ.length).isLegal target Γ Δ = true := by
  split
  · next hi =>
    cases Ty.beq_iff_eq.mp hi
    split
    · next ht =>
      cases Ty.beq_iff_eq.mp ht
      have h32supp : target.supportsTy i32 = true := by
        have h1 := ((Bool.and_eq_true _ _).mp hsupp.2).1
        have h2 := ((Bool.and_eq_true _ _).mp h1).1
        exact ((Bool.and_eq_true _ _).mp h2).1
      have hw := widenWidth_mem_of_supports h32supp
      have hwpos : 0 < target.widenWidth 32 := (valid_bitWidth_spec hv hw).1
      have hsc : (toTFlat
          (splitLegalToLeaves target v8i32 idxL fun fi =>
           splitLegalToLeaves target v8i32 srcL fun fs =>
           let (i0, i1, i2, i3, i4, i5, i6, i7, ()) := fi
           let (s0, s1, s2, s3, s4, s5, s6, s7, ()) := fs
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i0 fun r0 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i1 fun r1 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i2 fun r2 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i3 fun r3 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i4 fun r4 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i5 fun r5 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i6 fun r6 =>
           scalarPermdOne (target.widenWidth 32) s0 s1 s2 s3 s4 s5 s6 s7 i7 fun r7 =>
           packLeavesToLegal target v8i32 (r0, r1, r2, r3, r4, r5, r6, r7, ()) fun res =>
             k res) Γ.length Δ.length).isLegal target Γ Δ = true := by
        refine splitLegalToLeaves_isLegal target v8i32 idxL hidx fun Γa fi ha hfi => ?_
        refine splitLegalToLeaves_isLegal target v8i32 srcL (hsrc.mono ha) fun Γb fs hb hfs => ?_
        have hfi' := hfi.mono hb
        rcases fi with ⟨i0, i1, i2, i3, i4, i5, i6, i7, ⟨⟩⟩
        rcases fs with ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨⟩⟩
        rcases hfi' with ⟨hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, _⟩
        rcases hfs with ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, _⟩
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i0
          hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hi0 _ fun Γ0 r0 e0 hr0 => ?_
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i1
          (hs0.mono e0) (hs1.mono e0) (hs2.mono e0) (hs3.mono e0)
          (hs4.mono e0) (hs5.mono e0) (hs6.mono e0) (hs7.mono e0) (hi1.mono e0) _
          fun Γ1 r1 e1 hr1 => ?_
        have q1 := e0.trans e1
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i2
          (hs0.mono q1) (hs1.mono q1) (hs2.mono q1) (hs3.mono q1)
          (hs4.mono q1) (hs5.mono q1) (hs6.mono q1) (hs7.mono q1) (hi2.mono q1) _
          fun Γ2 r2 e2 hr2 => ?_
        have q2 := q1.trans e2
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i3
          (hs0.mono q2) (hs1.mono q2) (hs2.mono q2) (hs3.mono q2)
          (hs4.mono q2) (hs5.mono q2) (hs6.mono q2) (hs7.mono q2) (hi3.mono q2) _
          fun Γ3 r3 e3 hr3 => ?_
        have q3 := q2.trans e3
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i4
          (hs0.mono q3) (hs1.mono q3) (hs2.mono q3) (hs3.mono q3)
          (hs4.mono q3) (hs5.mono q3) (hs6.mono q3) (hs7.mono q3) (hi4.mono q3) _
          fun Γ4 r4 e4 hr4 => ?_
        have q4 := q3.trans e4
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i5
          (hs0.mono q4) (hs1.mono q4) (hs2.mono q4) (hs3.mono q4)
          (hs4.mono q4) (hs5.mono q4) (hs6.mono q4) (hs7.mono q4) (hi5.mono q4) _
          fun Γ5 r5 e5 hr5 => ?_
        have q5 := q4.trans e5
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i6
          (hs0.mono q5) (hs1.mono q5) (hs2.mono q5) (hs3.mono q5)
          (hs4.mono q5) (hs5.mono q5) (hs6.mono q5) (hs7.mono q5) (hi6.mono q5) _
          fun Γ6 r6 e6 hr6 => ?_
        have q6 := q5.trans e6
        refine scalarPermdOne_isLegal target hw hwpos s0 s1 s2 s3 s4 s5 s6 s7 i7
          (hs0.mono q6) (hs1.mono q6) (hs2.mono q6) (hs3.mono q6)
          (hs4.mono q6) (hs5.mono q6) (hs6.mono q6) (hs7.mono q6) (hi7.mono q6) _
          fun Γ7 r7 e7 hr7 => ?_
        have d0 := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))
        have d1 := e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))
        have d2 := e3.trans (e4.trans (e5.trans (e6.trans e7)))
        have d3 := e4.trans (e5.trans (e6.trans e7))
        have d4 := e5.trans (e6.trans e7)
        have d5 := e6.trans e7
        exact packLeavesToLegal_isLegal target v8i32 (r0, r1, r2, r3, r4, r5, r6, r7, ())
          ⟨hr0.mono d0, hr1.mono d1, hr2.mono d2, hr3.mono d3,
           hr4.mono d4, hr5.mono d5, hr6.mono e7, hr7, trivial⟩
          fun Γ8 res e8 hres =>
            hk Γ8 res (((ha.trans hb).trans (q6.trans e7)).trans e8) hres
      split
      · next hkp =>
        by_cases hvec : target.vecIntOpSupported (.permd v8i32 v8i32) v8i32 false = true
        · simp only [hvec, ↓reduceIte]
          refine isLegal_let_op2_normal target (.permd v8i32 v8i32)
            (packedToTup hkp idxL).1 (packedToTup hkp srcL).1 _ rfl
            (isLegalOp_of_and4 hi hi hkp hvec rfl)
            (ArgsNormal_packedToTup hkp hidx).1 (ArgsNormal_packedToTup hkp hsrc).1 hkp ?_
          exact hk _ _ (CtxExtends.cons _ _)
            (ArgsNormal_tupToPacked hkp ⟨ArgNormal.head target Γ hkp, trivial⟩)
        · simp only [Bool.eq_false_iff.mpr hvec, Bool.false_eq_true, ↓reduceIte]
          exact hsc
      · exact hsc
    · exact hk Γ srcL (CtxExtends.refl Γ) hsrc
  · exact hk Γ srcL (CtxExtends.refl Γ) hsrc

private theorem legalOp_sha256rnds2_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty} (hv : target.valid = true) (h64 : 64 ∈ target.bitWidths)
    {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)} (hc : CLegal target Γ LG)
    {args₁ : Tup (Arg K) [v4i32, v4i32, v4i32]}
    {args₂ : Tup (Arg (LVar target K)) [v4i32, v4i32, v4i32]}
    (hargs : TRel (ArgRel LG) args₁ args₂)
    (hsupp : (target.supportsTy v4i32 && decide (32 ∈ target.bitWidths)) = true)
    (k : LVar target K v4i32 → Expr K KL rs)
    (hk : IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k) :
    (toTFlat (legalOp target (Op.mk .sha256rnds2 args₂) fun r => k r.1)
      Γ.length Δ.length).isLegal target Γ Δ = true := by
  rcases args₂ with ⟨cdgh, abef, wk, ⟨⟩⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
  have hc' := legalArg_isNormal hc hsupp.1 (ArgRel_triple hargs).1
  have ha := legalArg_isNormal hc hsupp.1 (ArgRel_triple hargs).2.1
  have hw := legalArg_isNormal hc hsupp.1 (ArgRel_triple hargs).2.2
  have hsc : (toTFlat (splitLegalToLeaves target v4i32 (legalArg target cdgh) fun fc =>
      splitLegalToLeaves target v4i32 (legalArg target abef) fun fa =>
      splitLegalToLeaves target v4i32 (legalArg target wk) fun fw =>
      packLeavesToWords64 target v4i32 fc fun wc =>
      packLeavesToWords64 target v4i32 fa fun wa =>
      packLeavesToWords64 target v4i32 fw fun ww =>
      words2ToDwords4 (wc.getD 0 (.imm 0#64)) (wc.getD 1 (.imm 0#64)) fun cd0 cd1 cd2 cd3 =>
      words2ToDwords4 (wa.getD 0 (.imm 0#64)) (wa.getD 1 (.imm 0#64)) fun ab0 ab1 ab2 ab3 =>
      words2ToDwords4 (ww.getD 0 (.imm 0#64)) (ww.getD 1 (.imm 0#64)) fun wk0 wk1 wk2 wk3 =>
      scalarSha256rnds2 cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 fun r0 r1 r2 r3 =>
      dwords4ToWords2 r0 r1 r2 r3 fun w0 w1 =>
      unpackWords64ToLeaves target [w0, w1] 0 v4i32 fun fres =>
      packLeavesToLegal target v4i32 fres fun res =>
        k res) Γ.length Δ.length).isLegal target Γ Δ = true := by
    refine splitLegalToLeaves_isLegal target v4i32 (legalArg target cdgh) hc' fun Γ1 fc h1 hfc =>
      ?_
    refine splitLegalToLeaves_isLegal target v4i32 (legalArg target abef) (ha.mono h1) fun Γ2 fa
      h2 hfa => ?_
    have h12 := h1.trans h2
    refine splitLegalToLeaves_isLegal target v4i32 (legalArg target wk) (hw.mono h12) fun Γ3 fw h3
      hfw => ?_
    have h13 := h12.trans h3
    refine packLeavesToWords64_isLegal target hv v4i32 hsupp.1 fc (hfc.mono (h2.trans h3)) fun Γ4
      wc h4 hwc => ?_
    refine packLeavesToWords64_isLegal target hv v4i32 hsupp.1 fa ((hfa.mono h3).mono h4) fun Γ5
      wa h5 hwa => ?_
    have h45 := h4.trans h5
    refine packLeavesToWords64_isLegal target hv v4i32 hsupp.1 fw (hfw.mono h45) fun Γ6 ww h6
      hww => ?_
    have h16 := h13.trans (h45.trans h6)
    refine words2ToDwords4_isLegal target hsupp.2 h64 _ _
      (ArgNormal_getD_i64 target h64 wc (fun x hx => (hwc x hx).mono (h5.trans h6)) 0)
      (ArgNormal_getD_i64 target h64 wc (fun x hx => (hwc x hx).mono (h5.trans h6)) 1)
      fun Γ7 cd0 cd1 cd2 cd3 h7 hcd0 hcd1 hcd2 hcd3 => ?_
    refine words2ToDwords4_isLegal target hsupp.2 h64 _ _
      (ArgNormal_getD_i64 target h64 wa (fun x hx => (hwa x hx).mono (h6.trans h7)) 0)
      (ArgNormal_getD_i64 target h64 wa (fun x hx => (hwa x hx).mono (h6.trans h7)) 1)
      fun Γ8 ab0 ab1 ab2 ab3 h8 hab0 hab1 hab2 hab3 => ?_
    refine words2ToDwords4_isLegal target hsupp.2 h64 _ _
      (ArgNormal_getD_i64 target h64 ww (fun x hx => (hww x hx).mono (h7.trans h8)) 0)
      (ArgNormal_getD_i64 target h64 ww (fun x hx => (hww x hx).mono (h7.trans h8)) 1)
      fun Γ9 wk0 wk1 wk2 wk3 h9 hwk0 hwk1 _ _ => ?_
    have h79 := h7.trans (h8.trans h9)
    have h89 := h8.trans h9
    refine scalarSha256rnds2_isLegal target hsupp.2 cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2
      wk3
      (hcd0.mono h89) (hcd1.mono h89) (hcd2.mono h89) (hcd3.mono h89)
      (hab0.mono h9) (hab1.mono h9) (hab2.mono h9) (hab3.mono h9) hwk0 hwk1
      fun Γ10 r0 r1 r2 r3 h10 hr0 hr1 hr2 hr3 => ?_
    exact legalOp_sha256_tail_isLegal target hv ((h16.trans h79).trans h10) h64 hsupp.2 hsupp.1
      r0 r1 r2 r3 hr0 hr1 hr2 hr3 _ hk
  dsimp only [legalOp]
  refine dite_isLegal (fun hp => ?_) (fun _ => hsc)
  have hkp : target.keepsPacked v4i32 = true := (Bool.and_eq_true _ _).mp hp |>.1
  have hsup : target.vecIntOpSupported .sha256rnds2 v4i32 false = true :=
    (Bool.and_eq_true _ _).mp hp |>.2
  have hl : target.legalTys v4i32 = [v4i32] := by simp [LegalTarget.legalTys, hkp]
  refine isLegal_let_op3_normal target .sha256rnds2 _ _ _ _ rfl
    (isLegalOp_of_and2 hkp hsup rfl)
    (ArgsNormal_cast_eq _ hl hc').1 (ArgsNormal_cast_eq _ hl ha).1
    (ArgsNormal_cast_eq _ hl hw).1 hkp ?_
  exact hk _ _ (CtxExtends.cons _ _)
    (ArgsNormal_cast_eq _ hl.symm ⟨ArgNormal.head target Γ hkp, trivial⟩)

public theorem legalOp_isLegal_part2 (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) {Γ : List (Ty × VarKind)} {LG : Ctx K (LVar target K)}
    (hc : CLegal target Γ LG) {ts : List Ty} {op₁ : Op K ts} {op₂ : Op (LVar target K) ts}
    (hop : OpRel LG op₁ op₂) (hsupp : target.supportsOpCode op₁.code = true)
    (hpart : isLegalOpPart2 op₁.code = true) (nv₁ : Nat := 0)
    {k : Tup (LVar target K) ts → Expr K KL rs}
    (hk : IsLegalCont target Γ Δ
      (fun Γ' res =>
      ∀ t v₂, (∃ v₁, ⟨t, v₁, v₂⟩ ∈ Tup.zip (Tup.levels ts nv₁) res) → ArgsNormal target Γ' v₂) k) :
    (toTFlat (legalOp target op₂ k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  have hcont1 := @legalOp_isLegal_cont1 target Γ Δ rs nv₁
  have hcont2 := @legalOp_isLegal_cont2 target Γ Δ rs nv₁
  have h64 := valid_mem64 hv
  rcases hop with @⟨_, _, code, args₁, args₂, hargs⟩
  dsimp only [Op.code] at hpart; dsimp only [Op.code, LegalTarget.supportsOpCode] at hsupp
  cases code with
  | udiv n | urem n =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    rcases hpb : legalArg target b with ⟨b', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb' := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only at ha' hb'; rw [hpa] at ha'; rw [hpb] at hb'
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]; rw [hpa, hpb]
    by_cases hn0 : (n == 0) = true
    · simp [hn0]
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      exact legalOp_bits2_cont_isLegal target hlegW _ rfl
        (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
        a' b' ha'.1 hb'.1 _ (hcont1 k hk)
  | sdiv n | srem n =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    rcases hpb : legalArg target b with ⟨b', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb' := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only at ha' hb'; rw [hpa] at ha'; rw [hpb] at hb'
    have hw := widenWidth_mem_of_supports hsupp
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]; rw [hpa, hpb]
    by_cases hn0 : (n == 0) = true
    · simp [hn0]
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        exact legalOp_bits2_cont_isLegal target hlegW _ rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          a' b' ha'.1 hb'.1 _ (hcont1 k hk)
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        exact legalOp_sdiv_widen_isLegal target hw hlegW _ rfl
          (fun _ => isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
          a' b' ha'.1 hb'.1 _ (hcont1 k hk)
  | udiv0 n => exact legalOp_udiv0rem0_isLegal target hv hc false n hargs hsupp nv₁ hk
  | sdiv0 n => exact legalOp_sdiv0rem0_isLegal target hv hc false n hargs hsupp nv₁ hk
  | urem0 n => exact legalOp_udiv0rem0_isLegal target hv hc true n hargs hsupp nv₁ hk
  | srem0 n => exact legalOp_sdiv0rem0_isLegal target hv hc true n hargs hsupp nv₁ hk
  | mkpair a b =>
    rcases args₂ with ⟨va, vb, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hla := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hlb := legalArg_isNormal hc hsupp.2 (ArgRel_pair hargs).2
    dsimp only [legalOp]
    refine dite_isLegal (fun hp => ?_) (fun hnp => ?_)
    · have hp' := hp
      simp only [LegalTarget.keepsPacked, LegalTarget.hasLegalLeaves, Bool.and_eq_true] at hp'
      have ha_pb := hp'.1.1
      refine packFromLegal_isLegal target ha_pb a hp'.2.1 _ hla fun Γ1 pa hExt1 hpa => ?_
      refine packFromLegal_isLegal target ha_pb b hp'.2.2 _ (hlb.mono hExt1) fun Γ2 pb hExt2 hpb =>
        ?_
      have hpa' := hpa.mono hExt2
      rw [toTFlat_let]; dsimp only [op2, Tup.levels_cons, Tup.levels_nil];
        rw [idxArgs_pair, TFlat.isLegal_let_mkpair]
      have hlpair : target.hasLegalLeaves (.pair a b) = true := by
        simp only [LegalTarget.hasLegalLeaves, Bool.and_eq_true]; exact hp'.2
      have hlegP : target.isLegalTy (.pair a b) = true := hp
      simp only [ha_pb, hlpair, hlegP, ↓reduceIte, Bool.true_and]
      have hchkA : (match idxArg Γ2.length pa with
          | .var idx =>
              checkVarKind Γ2 a
              (fun vk => (vk == .normal && target.isLegalTy a) || vk == .packedBridge) idx
          | .imm _ => target.isLegalTy a) = true := by
        cases pa with | imm _ => exact hpa' | var _ => exact hpa'.checkVarKind
      have hchkB : (match idxArg Γ2.length pb with
          | .var idx =>
              checkVarKind Γ2 b
              (fun vk => (vk == .normal && target.isLegalTy b) || vk == .packedBridge) idx
          | .imm _ => target.isLegalTy b) = true := by
        cases pb with | imm _ => exact hpb | var _ => exact hpb.checkVarKind
      cases pa <;> cases pb <;> dsimp only [idxArg] at hchkA hchkB ⊢ <;>
        simp only [hchkA, hchkB, Bool.true_and]
      all_goals
        let Γ3 := (.pair a b, VarKind.normal) :: Γ2
        have hlen3 : Γ3.length = Γ2.length + [a.pair b].length := by simp [Γ3]
        rw [← hlen3]
        exact hcont1 k hk Γ3 (tupToPacked hp (.var Γ2.length, ()))
          ((hExt1.trans hExt2).trans (CtxExtends.cons _ _))
          (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ2 hlegP, trivial⟩)
    · have hf := Bool.eq_false_iff.mpr hnp
      exact hcont1 k hk Γ (tupToSplit hf (tupAppend (legalArg target va) (legalArg target vb)))
        (CtxExtends.refl Γ)
        (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend hla hlb))
  | unpair a b =>
    rcases args₂ with ⟨vp, ⟨⟩⟩
    have hsuppP : target.supportsTy (.pair a b) = true := hsupp
    have ⟨hsa, hsb⟩ := (Bool.and_eq_true _ _).mp hsupp
    have hlp := legalArg_isNormal hc hsuppP (ArgRel_single hargs)
    dsimp only [legalOp]
    refine dite_isLegal (fun hp => ?_) (fun hnp => ?_)
    · have hp' := hp
      simp only [LegalTarget.keepsPacked, LegalTarget.hasLegalLeaves, Bool.and_eq_true] at hp'
      have ha_pb := hp'.1.1
      have hlegP : target.isLegalTy (.pair a b) = true := hp
      cases hv0 : (packedToTup hp (legalArg target vp)).1 with
      | imm c =>
        dsimp only
        exact hcont2 k hk Γ (encodeImm target a c.1) (encodeImm target b c.2) (CtxExtends.refl Γ)
          (ArgsNormal_encodeImm a hsa c.1) (ArgsNormal_encodeImm b hsb c.2)
      | var v =>
        dsimp only
        have hvn : ArgNormal target Γ (.pair a b) (.var v) := by
          have := (ArgsNormal_packedToTup hp hlp).1
          dsimp only at this
          change ArgNormal target Γ (a.pair b) (packedToTup hp (legalArg target vp)).1 at this
          rw [hv0] at this; exact this
        rw [toTFlat_let]; dsimp only [op1, Tup.levels_cons, Tup.levels_nil]
        rw [idxArgs_single, TFlat.isLegal_let_unpair]
        have hlpair : target.hasLegalLeaves (.pair a b) = true := by
          simp only [LegalTarget.hasLegalLeaves, Bool.and_eq_true]; exact hp'.2
        have hchkP : checkVarKind Γ (.pair a b)
            (fun vk => (vk == .normal && target.isLegalTy (.pair a b)) || vk == .unpackedBridge)
            (if v < Γ.length then Γ.length - 1 - v else Γ.length) = true :=
          (hvn.1.weaken_pred (fun vk hvk => by simp [hvk, hlegP])).checkVarKind
        dsimp only [idxArg]
        simp only [ha_pb, hlpair, hchkP, Bool.true_and]
        let ka := if target.isLegalTy a then VarKind.normal else .unpackedBridge
        let kb := if target.isLegalTy b then VarKind.normal else .unpackedBridge
        let Γ1 := pushTypes [(a, ka), (b, kb)] Γ
        have hExt1 : CtxExtends Γ Γ1 := CtxExtends.pushTypes _ _
        have hlen1' : Γ1.length = Γ.length + 2 := by simp [Γ1, pushTypes_length, Nat.add_comm]
        have hlen1 : Γ1.length = Γ.length + [a, b].length := by simpa using hlen1'
        rw [← hlen1]
        have hget0 : listGet? Γ1 (Γ1.length - 1 - Γ.length) = some (a, ka) := by
          have hrev : Γ1 = [(b, kb), (a, ka)] ++ Γ := rfl
          have hidx : Γ1.length - 1 - Γ.length = 1 := by omega
          rw [hidx, hrev]; rfl
        have hget1 : listGet? Γ1 (Γ1.length - 1 - (Γ.length + 1)) = some (b, kb) := by
          have hrev : Γ1 = [(b, kb), (a, ka)] ++ Γ := rfl
          have hidx : Γ1.length - 1 - (Γ.length + 1) = 0 := by omega
          rw [hidx, hrev]; rfl
        have hUa : UnpackBridgeArg target Γ1 a (.var Γ.length) := by
          refine ⟨⟨by omega, ka, hget0, ?_⟩, ?_⟩
          · by_cases haL : target.isLegalTy a = true <;> simp [ka, haL]
          · intro haL; refine ⟨by omega, .normal, ?_, rfl⟩; simpa [ka, haL] using hget0
        have hUb : UnpackBridgeArg target Γ1 b (.var (Γ.length + 1)) := by
          refine ⟨⟨by omega, kb, hget1, ?_⟩, ?_⟩
          · by_cases hbL : target.isLegalTy b = true <;> simp [kb, hbL]
          · intro hbL; refine ⟨by omega, .normal, ?_, rfl⟩; simpa [kb, hbL] using hget1
        change (toTFlat (unpackToLegal target a (.var Γ.length) fun la =>
          unpackToLegal target b (.var (Γ.length + 1)) fun lb => k (la, lb, ()))
            Γ1.length Δ.length).isLegal target Γ1 Δ = true
        refine unpackToLegal_isLegal target hv ha_pb a hp'.2.1 (.var Γ.length) hUa fun Γ2 la hExt12
          hla => ?_
        refine unpackToLegal_isLegal target hv ha_pb b hp'.2.2 (.var (Γ.length + 1))
          (hUb.mono hExt12)
          fun Γ3 lb hExt23 hlb => ?_
        exact hcont2 k hk Γ3 la lb (hExt1.trans (hExt12.trans hExt23)) (hla.mono hExt23) hlb
    · have hf := Bool.eq_false_iff.mpr hnp
      obtain ⟨hla, hlb⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hlp)
      exact hcont2 k hk Γ _ _ (CtxExtends.refl Γ) hla hlb
  | bitcast t u h =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only [legalOp]
    by_cases heq : t = u
    · simp only [heq, ↓reduceDIte]
      subst heq
      exact hcont1 k hk Γ (legalArg target a) (CtxExtends.refl Γ) ha
    · simp only [heq, ↓reduceDIte]
      have hfallback : (toTFlat (splitLegalToLeaves target t (legalArg target a) fun fx =>
          packLeavesToWords64 target t fx fun words =>
          unpackWords64ToLeaves target words 0 u fun fu =>
          packLeavesToLegal target u fu fun res =>
            k (res, ())) Γ.length Δ.length).isLegal target Γ Δ = true := by
        refine splitLegalToLeaves_isLegal target t (legalArg target a) ha fun Γ1 fx hExt1 hfx => ?_
        refine packLeavesToWords64_isLegal target hv t hsupp.1 fx hfx fun Γ2 words hExt2 hwords =>
          ?_
        refine unpackWords64ToLeaves_isLegal target hv words hwords 0 u hsupp.2 fun Γ3 fu hExt3
          hfu => ?_
        exact packLeavesToLegal_isLegal target u fu hfu fun Γ4 res hExt4 hres =>
          hcont1 k hk Γ4 res (((hExt1.trans hExt2).trans hExt3).trans hExt4) hres
      refine dite_isLegal (fun ht => ?_) (fun _ => hfallback)
      refine dite_isLegal (fun hu => ?_) (fun _ => hfallback)
      have htL : target.isLegalTy t = true := ((Bool.and_eq_true _ _).mp ht).1
      have htM := ((Bool.and_eq_true _ _).mp ht).2
      have huL : target.isLegalTy u = true := ((Bool.and_eq_true _ _).mp hu).1
      have huM := ((Bool.and_eq_true _ _).mp hu).2
      have hlt : target.legalTys t = [t] := by
        cases t with
        | bool => rfl
        | bits m => simp [LegalTarget.legalTys, beq_iff_eq.mp htM]
        | float _ => rfl
        | pair _ _ => simp [LegalTarget.isLegalTy] at htL; simp [LegalTarget.legalTys, htL]
      have hlu : target.legalTys u = [u] := by
        cases u with
        | bool => rfl
        | bits m => simp [LegalTarget.legalTys, beq_iff_eq.mp huM]
        | float _ => rfl
        | pair _ _ => simp [LegalTarget.isLegalTy] at huL; simp [LegalTarget.legalTys, huL]
      have hx' :
        ArgNormal target Γ t (cast (by rw [hlt]) (legalArg target a) : Tup (Arg K) [t]).1 :=
        (ArgsNormal_cast_eq _ hlt ha).1
      refine isLegal_let_op1_normal target (.bitcast t u h) _ _ rfl
        (isLegalOp_of_and3 htL huL (bne_iff_ne.mpr heq) rfl) hx' huL ?_
      exact hcont1 k hk _ _ (CtxExtends.cons _ _)
        (ArgsNormal_cast_eq _ hlu.symm ⟨ArgNormal.head target Γ huL, trivial⟩)
  | shufd t imm =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only [legalOp]
    exact legalShufd_isLegal target hv hsupp.2 imm t hsupp.1 (legalArg target a) ha (hcont1 k hk)
  | shufb t =>
    rcases args₂ with ⟨a, m, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hm := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalShufb_isLegal target hv hsupp.2 t hsupp.1 (legalArg target a) (legalArg target m) ha
      hm (hcont1 k hk)
  | alignr t imm =>
    rcases args₂ with ⟨hi, lo, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have hhi := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hlo := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalAlignr_isLegal target hv hsupp.2 imm t hsupp.1 (legalArg target hi)
      (legalArg target lo) hhi hlo (hcont1 k hk)
  | blendw t imm =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalBlendw_isLegal target hv hsupp.2 imm t hsupp.1 (legalArg target a)
      (legalArg target b) ha hb (hcont1 k hk)
  | sha256rnds2 =>
    exact legalOp_sha256rnds2_isLegal target hv h64 hc hargs hsupp (fun r => k (r, ()))
      (hcont1 k hk)
  | sha256msg1 =>
    rcases args₂ with ⟨w0123, w4, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalOp_sha256_pair_isLegal target hv h64 hsupp.1 hsupp.2 .sha256msg1 rfl
      (fun hkp hsup _ => isLegalOp_of_and2 hkp hsup rfl) w0123 w4 ha hb
      scalarSha256msg1
      (fun Γ6 a0 a1 a2 a3 b0 _ _ _ ha0 ha1 ha2 ha3 hb0 _ _ _ cont h =>
        scalarSha256msg1_isLegal target hsupp.2 a0 a1 a2 a3 b0 (.imm 0#32) (.imm 0#32) (.imm 0#32)
          ha0 ha1 ha2 ha3 hb0 fun Γ7 r0 r1 r2 r3 h7 hr0 hr1 hr2 hr3 =>
          h Γ7 r0 r1 r2 r3 h7 hr0 hr1 hr2 hr3)
      _ (hcont1 k hk)
  | sha256msg2 =>
    rcases args₂ with ⟨sums, w, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalOp_sha256_pair_isLegal target hv h64 hsupp.1 hsupp.2 .sha256msg2 rfl
      (fun hkp hsup _ => isLegalOp_of_and2 hkp hsup rfl) sums w ha hb
      scalarSha256msg2
      (fun Γ6 s0 s1 s2 s3 _ _ w2 w3 hs0 hs1 hs2 hs3 _ _ hw2 hw3 cont h =>
        scalarSha256msg2_isLegal target hsupp.2 s0 s1 s2 s3 (.imm 0#32) (.imm 0#32) w2 w3
          hs0 hs1 hs2 hs3 hw2 hw3 fun Γ7 r0 r1 r2 r3 h7 hr0 hr1 hr2 hr3 =>
          h Γ7 r0 r1 r2 r3 h7 hr0 hr1 hr2 hr3)
      _ (hcont1 k hk)
  | fadd t | fsub t | fmul t | fdiv t =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp]
    refine legalBinTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      _ _ (fun _ => rfl)
      (fun a b unif _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _ _
      (fun _ Γ' x _ cont hx _ hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      (fun _ _ Γ' x _ cont hx _ hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      (fun f hP Γ' x y cont hx hy hc' => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
        refine isLegal_let_op2_normal target _ x y _ rfl
          (isLegalOp_of_bool (decide_eq_true hf) rfl) hx hy hlegF ?_
        exact hc' _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF))
      t hsupp (legalArg target a) (legalArg target b) none ha hb (hcont1 k hk)
  | ffma t =>
    rcases args₂ with ⟨a, b, c, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_triple hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.1
    have hc' := legalArg_isNormal hc hsupp (ArgRel_triple hargs).2.2
    dsimp only [legalOp]
    refine legalTernaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      _ _ (fun _ => rfl)
      (fun a b _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _
      (fun _ Γ' x _ _ cont hx _ _ hcont => hcont Γ' x (CtxExtends.refl Γ') hx)
      (fun _ _ Γ' x _ _ cont hx _ _ hcont => hcont Γ' x (CtxExtends.refl Γ') hx)
      (fun f hP Γ' x y z cont hx hy hz hcont => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
        refine isLegal_let_op3_normal target (.ffma (.float f)) x y z _ rfl
          (isLegalOp_of_bool (decide_eq_true hf) rfl) hx hy hz hlegF ?_
        exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF))
      t hsupp (legalArg target a) (legalArg target b) (legalArg target c) ha hb hc'
      (hcont1 k hk)
  | fsqrt t | fneg t | fabs t =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_single hargs)
    dsimp only [legalOp]
    refine legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      _ _ (fun _ => rfl)
      (fun a b _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _
      (fun _ Γ' x cont hx hcont => hcont Γ' x (CtxExtends.refl Γ') hx)
      (fun _ _ Γ' x cont hx hcont => hcont Γ' x (CtxExtends.refl Γ') hx)
      (fun f hP Γ' x cont hx hcont => by
        have hf : f ∈ target.floatFmts :=
          (by simpa [LegalTarget.supportsTy] using hP : f ∈ target.floatFmts ∧ f.width ≤ 64).1
        have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
        refine isLegal_let_op1_normal target _ x _ rfl
          (isLegalOp_of_bool (decide_eq_true hf) rfl) hx hlegF ?_
        exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegF))
      t hsupp (legalArg target a) ha (hcont1 k hk)
  | fcmp o t m h =>
    subst h
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp]
    exact legalFCmpTree_isLegal target o t hsupp (legalArg target a) (legalArg target b) ha hb
      (hcont1 k hk)
  | fptoui f n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hf : f ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hsupp.1 : f ∈ target.floatFmts ∧ f.width ≤ 64).1
    have ha := (legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp.2
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op1_normal target (.fptoui f (target.widenWidth n))
          (legalArg target a).1 _ rfl
          (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) ha hlegW ?_
        exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
          ⟨ArgNormal.head target Γ hlegW, trivial⟩
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        refine isLegal_let_op1_normal target (.fptoui f (target.widenWidth n))
          (legalArg target a).1 _ rfl
          (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) ha hlegW ?_
        refine emitMaskToN_isLegal target hw (.var Γ.length) (ArgNormal.head target Γ hlegW) fun Γ2
          rm hExt2 hrm => ?_
        exact hcont1 k hk Γ2 (rm, ()) ((CtxExtends.cons _ _).trans hExt2) ⟨hrm, trivial⟩
  | fptosi f n =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hf : f ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hsupp.1 : f ∈ target.floatFmts ∧ f.width ≤ 64).1
    rcases hpa : legalArg target a with ⟨a', ⟨⟩⟩
    have ha' := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only at ha'; rw [hpa] at ha'
    have ha := ha'.1
    have hw := widenWidth_mem_of_supports hsupp.2
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    dsimp only [legalOp]; rw [hpa]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hlegW, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op1_normal target (.fptosi f (target.widenWidth n)) a' _ rfl
          (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) ha hlegW ?_
        exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
          ⟨ArgNormal.head target Γ hlegW, trivial⟩
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        refine isLegal_let_op1_normal target (.fptosi f (target.widenWidth n)) a' _ rfl
          (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) ha hlegW ?_
        let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ
        refine emitMaskToN_isLegal target hw (.var Γ.length) (ArgNormal.head target Γ hlegW) fun Γ2
          rm hExt2 hrm => ?_
        exact hcont1 k hk Γ2 (rm, ()) ((CtxExtends.cons _ _).trans hExt2) ⟨hrm, trivial⟩
  | uitofp n f =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hf : f ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hsupp.1 : f ∈ target.floatFmts ∧ f.width ≤ 64).1
    have ha := (legalArg_isNormal hc hsupp.2 (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp.2
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      refine isLegal_let_op1_normal target (.uitofp (target.widenWidth n) f) (.imm _) _ rfl
        (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) hlegW hlegF ?_
      exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ hlegF, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      refine isLegal_let_op1_normal target (.uitofp (target.widenWidth n) f) (legalArg target a).1 _
        rfl
        (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) ha hlegF ?_
      exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ hlegF, trivial⟩
  | sitofp n f =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hf : f ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hsupp.1 : f ∈ target.floatFmts ∧ f.width ≤ 64).1
    have ha := (legalArg_isNormal hc hsupp.2 (ArgRel_single hargs)).1
    have hw := widenWidth_mem_of_supports hsupp.2
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
    dsimp only [legalOp]
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]
      refine isLegal_let_op1_normal target (.sitofp (target.widenWidth n) f) (.imm _) _ rfl
        (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) hlegW hlegF ?_
      exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ hlegF, trivial⟩
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      refine emitSextToW_isLegal target hw (legalArg target a).1 ha fun Γ1 sa hExt1 hsa => ?_
      refine isLegal_let_op1_normal target (.sitofp (target.widenWidth n) f) sa _ rfl
        (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hw) rfl) hsa hlegF ?_
      exact hcont1 k hk _ (.var Γ1.length, ()) (hExt1.trans (CtxExtends.cons _ _))
        ⟨ArgNormal.head target Γ1 hlegF, trivial⟩
  | fcvt f g =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hf : f ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hsupp.1 : f ∈ target.floatFmts ∧ f.width ≤ 64).1
    have hg : g ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hsupp.2 : g ∈ target.floatFmts ∧ g.width ≤ 64).1
    have ha := (legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)).1
    have hlegG : target.isLegalTy (.float g) = true := isLegalTy_float hg
    dsimp only [legalOp]
    refine isLegal_let_op1_normal target (.fcvt f g) (legalArg target a).1 _ rfl
      (isLegalOp_of_and2 (decide_eq_true hf) (decide_eq_true hg) rfl) ha hlegG ?_
    exact hcont1 k hk _ (.var Γ.length, ()) (CtxExtends.cons _ _)
      ⟨ArgNormal.head target Γ hlegG, trivial⟩
  | prefetch h => exact legalOp_prefetch_isLegal target hv hc h hargs hsupp nv₁ hk
  | pcmpMask o t =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    have ha := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp, legalOpPcmpMask]
    exact legalBinTree_isLegal target (fun u => target.supportsTy u = true)
      (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
      (.pcmpMask o) (fun u _ => target.vecIntOpSupported (.pcmpMask o u) u false) (fun _ => rfl)
      (fun _ _ _ _ hp hvs => isLegalOp_of_and2 hp hvs rfl)
      _ _ _ _
      (fun _ Γ' x _ cont hx _ hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      (fun n hP Γ' x y cont hx hy hc' =>
        legalPcmpMaskBits_isLegal target hv o n hP x y cont hx hy hc')
      (fun _ _ Γ' x _ cont hx _ hc' => hc' Γ' x (CtxExtends.refl Γ') hx)
      t hsupp (legalArg target a) (legalArg target b) none ha hb (hcont1 k hk)
  | vmovemask t =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    have hw64 : target.widenWidth 64 = 64 := widenWidth_eq_self_of_mem target hsupp.2
    have hleg64 : target.isLegalTy (.bits (target.widenWidth 64)) = true := by
      simpa [LegalTarget.isLegalTy, hw64] using hsupp.2
    dsimp only [legalOp, legalOpVmovemask]
    refine dite_isLegal (fun _ => ?_) (fun h => absurd hw64 h)
    by_cases hc : (isPosBitsTree t && decide (leafCount t ≤ 64)) = true
    · rw [ite_eq_left hc]
      exact legalCollectMsbs_isLegal target hsupp.2 hw64 t hsupp.1 (legalArg target a) ha
        fun Γ1 r h1 hr => hcont1 k hk Γ1 (r, ()) h1 ⟨hr, trivial⟩
    · rw [ite_eq_right hc]; exact hcont1 k hk Γ (.imm _, ()) (CtxExtends.refl Γ) ⟨hleg64, trivial⟩
  | splat s v =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only [legalOp, legalOpSplat]
    exact legalSplat_isLegal target s v hsupp.2 (legalArg target a) ha (hcont1 k hk)
  | extractLane v e i =>
    rcases args₂ with ⟨a, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_single hargs)
    dsimp only [legalOp, legalOpExtractLane]
    exact legalExtractLane_isLegal target e hsupp.2 v i (legalArg target a) ha (hcont1 k hk)
  | insertLane v e i =>
    rcases args₂ with ⟨a, b, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have ha := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hb := legalArg_isNormal hc hsupp.2 (ArgRel_pair hargs).2
    dsimp only [legalOp, legalOpInsertLane]
    exact legalInsertLane_isLegal target e v i (legalArg target b) (legalArg target a) hb ha
      (hcont1 k hk)
  | perm128 t imm =>
    rcases args₂ with ⟨ax, ay, ⟨⟩⟩
    have hx := legalArg_isNormal hc hsupp (ArgRel_pair hargs).1
    have hy := legalArg_isNormal hc hsupp (ArgRel_pair hargs).2
    dsimp only [legalOp, legalOpPerm128]
    exact legalPerm128_isLegal target imm t hsupp (legalArg target ax) (legalArg target ay) hx hy
      (hcont1 k hk)
  | permd idxTy t =>
    rcases args₂ with ⟨aIdx, aSrc, ⟨⟩⟩
    simp only [Bool.and_eq_true] at hsupp
    have hidx := legalArg_isNormal hc hsupp.1 (ArgRel_pair hargs).1
    have hsrc := legalArg_isNormal hc hsupp.2 (ArgRel_pair hargs).2
    dsimp only [legalOp, legalOpPermd]
    exact legalOpPermd_isLegal target hv idxTy t hsupp (legalArg target aIdx) (legalArg target aSrc)
      hidx hsrc (fun r => k (r, ())) (hcont1 k hk)
  | copy _ | declassify _ | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _
  | ternlog _ _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _ | fshl _ | fshr _
  | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _ | cmp _ _ _ _ | select _
  | blend _ _ _ | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | addc _ | subb _
  | umulw _ | smulw _ => cases hpart

end LegalIsLegal

end LeanQbe.T
