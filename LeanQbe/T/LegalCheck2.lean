module

public import LeanQbe.T.LegalCheck2a

/-!
# Target legality proofs for `LeanQbe.T.Legal` (Part 2b: Tree Lifters & 128-bit SIMD)
-/

set_option autoImplicit false

namespace LeanQbe.T

section LegalIsLegal

/-! ### Tree lifters & explicit 128-bit SIMD legality -/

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

private theorem ite_isLegal {target : LegalTarget} {Γ : List (Ty × VarKind)} {Δ : List (List Ty)}
    {rs : List Ty} {p : Prop} [Decidable p] {t e : Expr K KL rs}
    (ht : p → (toTFlat t Γ.length Δ.length).isLegal target Γ Δ = true)
    (he : ¬p → (toTFlat e Γ.length Δ.length).isLegal target Γ Δ = true) :
    (toTFlat (if p then t else e) Γ.length Δ.length).isLegal target Γ Δ = true := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ht h
  · rw [ite_eq_right h]; exact he h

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
    {op : OpCode as rs} {u a b c d : Bool}
    (ha : a = true) (hb : b = true) (hc : c = true) (hd : d = true)
    (h : target.isLegalOp op u = (a && b && c && d)) :
    target.isLegalOp op u = true := by
  rw [h, ha, hb, hc, hd]; rfl

private theorem isUniformImmShift_idxArgs_eq_aux {as bs : List Ty} (code : OpCode as bs) :
    ∀ {u : Ty} (h : as = [u, u]) (nv : Nat) (x y : Arg K u),
      isUniformImmShift code (cast (congrArg (Tup (Arg K)) h.symm)
        (show Tup (Arg K) [u, u] from (idxArg nv x, idxArg nv y, ()))) =
        checkUniformImmShift u code y := by
  intro u h nv x y
  cases code <;> (try cases h) <;> first | rfl | (cases y <;> rfl)

private theorem isUniformImmShift_idxArgs_eq (u : Ty) (code : OpCode [u, u] [u])
    (nv : Nat) (x y : Arg K u) :
    isUniformImmShift code (idxArg nv x, idxArg nv y, ()) = checkUniformImmShift u code y :=
  isUniformImmShift_idxArgs_eq_aux code rfl nv x y

public theorem legalUnaryTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (P : Ty → Prop) (hP_pair : ∀ a b, P (.pair a b) → P a ∧ P b)
    (mkCode : (u : Ty) → OpCode [u] [u])
    (vecSupported : (u : Ty) → Bool)
    (hmkNe : ∀ u, (mkCode u).isPackBridge = false)
    (hvecOp : ∀ a b, P (.pair a b) → target.keepsPacked (.pair a b) = true →
      vecSupported (.pair a b) = true → target.isLegalOp (mkCode (.pair a b)) false = true)
    (onBool : Arg K .bool → (Arg K .bool → Expr K KL rs) → Expr K KL rs)
    (onBits : (n : Nat) → Arg K (.bits (target.widenWidth n)) →
      (Arg K (.bits (target.widenWidth n)) → Expr K KL rs) → Expr K KL rs)
    (onFloat : (f : Fmt) → Arg K (.float f) → (Arg K (.float f) → Expr K KL rs) → Expr K KL rs)
    (hB : P .bool → ∀ {Γ'} (x : Arg K .bool) (cont : Arg K .bool → Expr K KL rs),
      ArgNormal target Γ' .bool x →
        IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' .bool r) cont →
      (toTFlat (onBool x cont) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (hBi : ∀ n, P (.bits n) → ∀ {Γ'} (x : Arg K (.bits (target.widenWidth n)))
        (cont : Arg K (.bits (target.widenWidth n)) → Expr K KL rs),
      ArgNormal target Γ' (.bits (target.widenWidth n)) x →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' (.bits (target.widenWidth n)) r)
        cont →
      (toTFlat (onBits n x cont) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (hF : ∀ f, P (.float f) →
      ∀ {Γ'} (x : Arg K (.float f)) (cont : Arg K (.float f) → Expr K KL rs),
      ArgNormal target Γ' (.float f) x →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' (.float f) r) cont →
      (toTFlat (onFloat f x cont) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, P t →
      (xs : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalUnaryTree target mkCode vecSupported onBool onBits onFloat t xs k) Γ.length
        Δ.length).isLegal target Γ Δ = true
  | .bool, Γ, hP, (x, ()), hxs, k, hk =>
    hB hP x _ hxs.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .bits n, Γ, hP, (x, ()), hxs, k, hk =>
    hBi n hP x _ hxs.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .float f, Γ, hP, (x, ()), hxs, k, hk =>
    hF f hP x _ hxs.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .pair t1 t2, Γ, hP, xs, hxs, k, hk => by
    obtain ⟨hP1, hP2⟩ := hP_pair t1 t2 hP
    dsimp only [legalUnaryTree]
    refine dite_isLegal (fun hp => ?_) (fun hnp => ?_)
    · by_cases hvs : vecSupported (.pair t1 t2) = true
      · simp only [hvs, ↓reduceIte]
        have hxs' := ArgsNormal_packedToTup hp hxs
        have hcode : target.isLegalOp (mkCode (.pair t1 t2)) false = true := hvecOp t1 t2 hP hp hvs
        refine isLegal_let_op1_normal target (mkCode (.pair t1 t2)) (packedToTup hp xs).1 _
          (hmkNe _) hcode hxs'.1 hp ?_
        exact hk _ (tupToPacked hp (.var Γ.length, ())) (CtxExtends.cons _ _)
          (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ hp, trivial⟩)
      · have hvsf : vecSupported (.pair t1 t2) = false := Bool.eq_false_iff.mpr hvs
        simp only [hvsf, Bool.false_eq_true, ↓reduceIte]
        refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs hxs fun Γ1 fx hExt1 hfx => ?_
        have hgoS : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, P u →
            (fxu : Tup (Arg K) (target.leafTys u)) → ArgsNormal target Γ' fxu →
            ∀ {cont : Tup (Arg K) (target.leafTys u) → Expr K KL rs},
            IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
            (toTFlat (legalUnaryTree.goS target onBool onBits onFloat u fxu cont) Γ'.length
              Δ.length).isLegal target Γ' Δ = true := by
          intro u
          induction u with
          | bool =>
            intro Γ' hPu (a, ()) ha cont hcont
            exact hB hPu a _ ha.1 fun Γ'' r hExt hr => hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | bits n =>
            intro Γ' hPu (a, ()) ha cont hcont
            exact hBi n hPu a _ ha.1 fun Γ'' r hExt hr => hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | float f =>
            intro Γ' hPu (a, ()) ha cont hcont
            exact hF f hPu a _ ha.1 fun Γ'' r hExt hr => hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | pair u1 u2 ih1 ih2 =>
            intro Γ' hPu fxu hfxu cont hcont
            obtain ⟨hPu1, hPu2⟩ := hP_pair u1 u2 hPu
            obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
            refine ih1 hPu1 _ hx1 fun Γa r1 hExta hr1 => ?_
            exact ih2 hPu2 _ (hx2.mono hExta) fun Γb r2 hExtb hr2 =>
              hcont Γb (tupAppend r1 r2) (hExta.trans hExtb)
                (ArgsNormal_tupAppend (hr1.mono hExtb) hr2)
        refine hgoS (.pair t1 t2) hP fx hfx fun Γ2 fres hExt2 hfres => ?_
        exact packLeavesToLegal_isLegal target (.pair t1 t2) fres hfres
          fun Γ3 res hExt3 hres => hk Γ3 res ((hExt1.trans hExt2).trans hExt3) hres
    · have hf := Bool.eq_false_iff.mpr hnp
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hxs)
      refine legalUnaryTree_isLegal target P hP_pair mkCode vecSupported hmkNe hvecOp
        onBool onBits onFloat hB hBi hF t1 hP1 _ hx1 fun Γ1 r1 hExt1 hr1 => ?_
      refine legalUnaryTree_isLegal target P hP_pair mkCode vecSupported hmkNe hvecOp
        onBool onBits onFloat hB hBi hF t2 hP2 _ (hx2.mono hExt1) fun Γ2 r2 hExt2 hr2 => ?_
      exact hk Γ2 (tupToSplit hf (tupAppend r1 r2)) (hExt1.trans hExt2)
        (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend (hr1.mono hExt2) hr2))

public theorem legalBswapTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalBswapTree target t xs k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  intro t Γ hsupp xs hxs k hk
  dsimp only [legalBswapTree]
  refine legalUnaryTree_isLegal target (fun u => target.supportsTy u = true)
    (fun a b h => by simpa [LegalTarget.supportsTy, Bool.and_eq_true] using h)
    .bswap (fun _ => false) (fun _ => rfl) (fun _ _ _ _ hf => by cases hf)
    _ _ _
    (fun _ Γ' x cont hx hcont => hcont Γ' x (CtxExtends.refl Γ') hx)
    ?_ ?_ t hsupp xs hxs hk
  · intro n hPn Γ' x cont hx hcont
    have hw := widenWidth_mem_of_supports hPn
    have hwle := le_widenWidth_of_supports hPn
    have ⟨_, hw8, _⟩ := valid_bitWidth_spec hv hw
    have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
    by_cases hnb0 : (8 * (n / 8) == 0) = true
    · simp only [hnb0, ↓reduceIte]; exact hcont Γ' (.imm 0#_) (CtxExtends.refl Γ') hlegW
    · simp only [hnb0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnb8 : (8 * (n / 8) == 8) = true
      · simp only [hnb8, ↓reduceIte]
        by_cases hn8 : (n == 8) = true
        · simp only [hn8, ↓reduceIte]; exact hcont Γ' x (CtxExtends.refl Γ') hx
        · simp only [hn8, Bool.false_eq_true, ↓reduceIte]
          exact emitMaskToN_isLegal target hw x hx hcont
      · simp only [hnb8, Bool.false_eq_true, ↓reduceIte]
        have hn16 : 16 ≤ n := by
          have hne0 : 8 * (n / 8) ≠ 0 := by simpa using hnb0
          have hne8 : 8 * (n / 8) ≠ 8 := by simpa using hnb8
          omega
        have hw8gt : 8 < target.widenWidth n := by omega
        by_cases hnw : (n == target.widenWidth n) = true
        · simp only [hnw, ↓reduceIte]
          refine isLegal_let_op1_normal target (.bswap (.bits (target.widenWidth n))) x _ rfl
            (isLegalOp_of_and3 (decide_eq_true hw) (beq_iff_eq.mpr hw8)
              (decide_eq_true hw8gt) rfl) hx hlegW ?_
          exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' hlegW)
        · simp only [hnw, Bool.false_eq_true, ↓reduceIte, hw8, beq_iff_eq, ↓reduceIte]
          refine isLegal_let_op1_normal target (.bswap (.bits (target.widenWidth n))) x _ rfl
            (isLegalOp_of_and3 (decide_eq_true hw) (beq_iff_eq.mpr hw8)
              (decide_eq_true hw8gt) rfl) hx hlegW ?_
          let Γ1 := (.bits (target.widenWidth n), VarKind.normal) :: Γ'
          refine isLegal_let_op2_normal target (.lshr (.bits (target.widenWidth n)))
            (.var Γ'.length) (.imm _) _ rfl
            (isLegalOp_of_bool (decide_eq_true hw) rfl)
            (ArgNormal.head target Γ' hlegW) hlegW hlegW ?_
          let Γ2 := (.bits (target.widenWidth n), VarKind.normal) :: Γ1
          exact hcont Γ2 (.var Γ1.length) ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _))
            (ArgNormal.head target Γ1 hlegW)
  · intro f hPf Γ' x cont hx hcont
    have hf : f ∈ target.floatFmts :=
      (by simpa [LegalTarget.supportsTy] using hPf : f ∈ target.floatFmts ∧ f.width ≤ 64).1
    have ⟨hfw, _⟩ := valid_float_spec hv hf
    have ⟨_, hfw8, _⟩ := valid_bitWidth_spec hv hfw
    have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
    have hlegFw : target.isLegalTy (.bits f.width) = true := isLegalTy_bits hfw
    by_cases hfw_eq8 : (f.width == 8) = true
    · simp only [hfw_eq8, ↓reduceIte]; exact hcont Γ' x (CtxExtends.refl Γ') hx
    · simp only [hfw_eq8, Bool.false_eq_true, ↓reduceIte]
      have hfw_gt8 : 8 < f.width := by cases f <;> decide
      refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) x _ rfl
        (isLegalOp_of_and3 hlegF hlegFw rfl rfl) hx hlegFw ?_
      let Γ1 := (.bits f.width, VarKind.normal) :: Γ'
      have hExt1 : CtxExtends Γ' Γ1 := CtxExtends.cons _ _
      refine isLegal_let_op1_normal target (.bswap (.bits f.width)) (.var Γ'.length) _ rfl
        (isLegalOp_of_and3 (decide_eq_true hfw) (beq_iff_eq.mpr hfw8)
          (decide_eq_true hfw_gt8) rfl)
        (ArgNormal.head target Γ' hlegFw) hlegFw ?_
      let Γ2 := (.bits f.width, VarKind.normal) :: Γ1
      have hExt2 : CtxExtends Γ' Γ2 := hExt1.trans (CtxExtends.cons _ _)
      refine isLegal_let_op1_normal target (.bitcast (.bits f.width) (.float f) rfl)
        (.var Γ1.length) _ rfl (isLegalOp_of_and3 hlegFw hlegF rfl rfl)
        (ArgNormal.head target Γ1 hlegFw) hlegF ?_
      exact hcont _ (.var Γ2.length) (hExt2.trans (CtxExtends.cons _ _))
        (ArgNormal.head target Γ2 hlegF)

public theorem legalTernaryTree_isLegal (target : LegalTarget) {Δ : List (List Ty)}
    {rs : List Ty}
    (P : Ty → Prop) (hP_pair : ∀ a b, P (.pair a b) → P a ∧ P b)
    (mkCode : (u : Ty) → OpCode [u, u, u] [u])
    (vecSupported : (u : Ty) → Bool)
    (hmkNe : ∀ u, (mkCode u).isPackBridge = false)
    (hvecOp : ∀ a b, P (.pair a b) → target.keepsPacked (.pair a b) = true →
      vecSupported (.pair a b) = true → target.isLegalOp (mkCode (.pair a b)) false = true)
    (onBool : Arg K .bool → Arg K .bool → Arg K .bool → (Arg K .bool → Expr K KL rs) → Expr K KL rs)
    (onBits : (n : Nat) → Arg K (.bits (target.widenWidth n)) →
      Arg K (.bits (target.widenWidth n)) →
      Arg K (.bits (target.widenWidth n)) → (Arg K (.bits (target.widenWidth n)) → Expr K KL rs) →
        Expr K KL rs)
    (onFloat : (f : Fmt) → Arg K (.float f) → Arg K (.float f) → Arg K (.float f) →
      (Arg K (.float f) → Expr K KL rs) → Expr K KL rs)
    (hB : P .bool → ∀ {Γ'} (a b c : Arg K .bool) (cont : Arg K .bool → Expr K KL rs),
      ArgNormal target Γ' .bool a → ArgNormal target Γ' .bool b → ArgNormal target Γ' .bool c →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' .bool r) cont →
      (toTFlat (onBool a b c cont) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (hBi : ∀ n, P (.bits n) → ∀ {Γ'} (a b c : Arg K (.bits (target.widenWidth n)))
        (cont : Arg K (.bits (target.widenWidth n)) → Expr K KL rs),
      ArgNormal target Γ' (.bits (target.widenWidth n)) a →
        ArgNormal target Γ' (.bits (target.widenWidth n)) b →
      ArgNormal target Γ' (.bits (target.widenWidth n)) c →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' (.bits (target.widenWidth n)) r)
        cont →
      (toTFlat (onBits n a b c cont) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (hF : ∀ f, P (.float f) →
      ∀ {Γ'} (a b c : Arg K (.float f)) (cont : Arg K (.float f) → Expr K KL rs),
      ArgNormal target Γ' (.float f) a → ArgNormal target Γ' (.float f) b →
        ArgNormal target Γ' (.float f) c →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' (.float f) r) cont →
      (toTFlat (onFloat f a b c cont) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, P t →
      (xs ys zs : Tup (Arg K) (target.legalTys t)) →
      ArgsNormal target Γ xs → ArgsNormal target Γ ys → ArgsNormal target Γ zs →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalTernaryTree target mkCode vecSupported onBool onBits onFloat t xs ys zs k)
        Γ.length Δ.length).isLegal target Γ Δ = true
  | .bool, Γ, hP, (a, ()), (b, ()), (c, ()), hxs, hys, hzs, k, hk =>
    hB hP a b c _ hxs.1 hys.1 hzs.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .bits n, Γ, hP, (a, ()), (b, ()), (c, ()), hxs, hys, hzs, k, hk =>
    hBi n hP a b c _ hxs.1 hys.1 hzs.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .float f, Γ, hP, (a, ()), (b, ()), (c, ()), hxs, hys, hzs, k, hk =>
    hF f hP a b c _ hxs.1 hys.1 hzs.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .pair t1 t2, Γ, hP, xs, ys, zs, hxs, hys, hzs, k, hk => by
    obtain ⟨hP1, hP2⟩ := hP_pair t1 t2 hP
    dsimp only [legalTernaryTree]
    refine dite_isLegal (fun hp => ?_) (fun hnp => ?_)
    · by_cases hvs : vecSupported (.pair t1 t2) = true
      · simp only [hvs, ↓reduceIte]
        have hxs' := ArgsNormal_packedToTup hp hxs
        have hys' := ArgsNormal_packedToTup hp hys
        have hzs' := ArgsNormal_packedToTup hp hzs
        have hcode : target.isLegalOp (mkCode (.pair t1 t2)) false = true := hvecOp t1 t2 hP hp hvs
        refine isLegal_let_op3_normal target (mkCode (.pair t1 t2))
          (packedToTup hp xs).1 (packedToTup hp ys).1 (packedToTup hp zs).1 _
          (hmkNe _) hcode hxs'.1 hys'.1 hzs'.1 hp ?_
        exact hk _ (tupToPacked hp (.var Γ.length, ())) (CtxExtends.cons _ _)
          (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ hp, trivial⟩)
      · have hvsf : vecSupported (.pair t1 t2) = false := Bool.eq_false_iff.mpr hvs
        simp only [hvsf, Bool.false_eq_true, ↓reduceIte]
        refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs hxs fun Γ1 fx hExt1 hfx => ?_
        refine splitLegalToLeaves_isLegal target (.pair t1 t2) ys (hys.mono hExt1) fun Γ2 fy hExt2
          hfy => ?_
        have h12 := hExt1.trans hExt2
        refine splitLegalToLeaves_isLegal target (.pair t1 t2) zs (hzs.mono h12) fun Γ3 fz hExt3
          hfz => ?_
        have h13 := h12.trans hExt3
        have hgoS : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, P u →
            (fxu fyu fzu : Tup (Arg K) (target.leafTys u)) →
            ArgsNormal target Γ' fxu → ArgsNormal target Γ' fyu → ArgsNormal target Γ' fzu →
            ∀ {cont : Tup (Arg K) (target.leafTys u) → Expr K KL rs},
            IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
            (toTFlat (legalTernaryTree.goS target onBool onBits onFloat u fxu fyu fzu cont)
              Γ'.length Δ.length).isLegal target Γ' Δ = true := by
          intro u
          induction u with
          | bool =>
            intro Γ' hPu (a, ()) (b, ()) (c, ()) ha hb hc cont hcont
            exact hB hPu a b c _ ha.1 hb.1 hc.1 fun Γ'' r hExt hr =>
              hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | bits n =>
            intro Γ' hPu (a, ()) (b, ()) (c, ()) ha hb hc cont hcont
            exact hBi n hPu a b c _ ha.1 hb.1 hc.1 fun Γ'' r hExt hr =>
              hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | float f =>
            intro Γ' hPu (a, ()) (b, ()) (c, ()) ha hb hc cont hcont
            exact hF f hPu a b c _ ha.1 hb.1 hc.1 fun Γ'' r hExt hr =>
              hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | pair u1 u2 ih1 ih2 =>
            intro Γ' hPu fxu fyu fzu hfxu hfyu hfzu cont hcont
            obtain ⟨hPu1, hPu2⟩ := hP_pair u1 u2 hPu
            obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
            obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit hfyu
            obtain ⟨hz1, hz2⟩ := ArgsNormal_tupSplit hfzu
            refine ih1 hPu1 _ _ _ hx1 hy1 hz1 fun Γa r1 hExta hr1 => ?_
            exact ih2 hPu2 _ _ _ (hx2.mono hExta) (hy2.mono hExta) (hz2.mono hExta)
              fun Γb r2 hExtb hr2 =>
                hcont Γb (tupAppend r1 r2) (hExta.trans hExtb)
                (ArgsNormal_tupAppend (hr1.mono hExtb) hr2)
        refine hgoS (.pair t1 t2) hP fx fy fz (hfx.mono (hExt2.trans hExt3)) (hfy.mono hExt3) hfz
          fun Γ4 fres hExt4 hfres => ?_
        exact packLeavesToLegal_isLegal target (.pair t1 t2) fres hfres
          fun Γ5 res hExt5 hres => hk Γ5 res ((h13.trans hExt4).trans hExt5) hres
    · have hf := Bool.eq_false_iff.mpr hnp
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hxs)
      obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hys)
      obtain ⟨hz1, hz2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hzs)
      refine legalTernaryTree_isLegal target P hP_pair mkCode vecSupported hmkNe hvecOp
        onBool onBits onFloat hB hBi hF t1 hP1 _ _ _ hx1 hy1 hz1 fun Γ1 r1 hExt1 hr1 => ?_
      refine legalTernaryTree_isLegal target P hP_pair mkCode vecSupported hmkNe hvecOp
        onBool onBits onFloat hB hBi hF t2 hP2 _ _ _ (hx2.mono hExt1) (hy2.mono hExt1)
          (hz2.mono hExt1)
        fun Γ2 r2 hExt2 hr2 => ?_
      exact hk Γ2 (tupToSplit hf (tupAppend r1 r2)) (hExt1.trans hExt2)
        (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend (hr1.mono hExt2) hr2))

public theorem legalBinTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (P : Ty → Prop) (hP_pair : ∀ a b, P (.pair a b) → P a ∧ P b)
    (mkCode : (u : Ty) → OpCode [u, u] [u])
    (vecSupported : (u : Ty) → Bool → Bool)
    (hmkNe : ∀ u, (mkCode u).isPackBridge = false)
    (hvecOp : ∀ a b unif, P (.pair a b) → target.keepsPacked (.pair a b) = true →
      vecSupported (.pair a b) unif = true → target.isLegalOp (mkCode (.pair a b)) unif = true)
    (onBool : Arg K .bool → Arg K .bool → (Arg K .bool → Expr K KL rs) → Expr K KL rs)
    (onBits : (n : Nat) → Arg K (.bits (target.widenWidth n)) →
      Arg K (.bits (target.widenWidth n)) →
      (Arg K (.bits (target.widenWidth n)) → Expr K KL rs) → Expr K KL rs)
    (onFloat : (f : Fmt) → Arg K (.float f) → Arg K (.float f) → (Arg K (.float f) → Expr K KL rs) →
      Expr K KL rs)
    (uniformImmRhs : (u : Ty) → Arg (LVar target K) u → Bool)
    (hB : P .bool → ∀ {Γ'} (a b : Arg K .bool) (cont : Arg K .bool → Expr K KL rs),
      ArgNormal target Γ' .bool a → ArgNormal target Γ' .bool b →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' .bool r) cont →
      (toTFlat (onBool a b cont) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (hBi : ∀ n, P (.bits n) → ∀ {Γ'} (a b : Arg K (.bits (target.widenWidth n)))
        (cont : Arg K (.bits (target.widenWidth n)) → Expr K KL rs),
      ArgNormal target Γ' (.bits (target.widenWidth n)) a →
        ArgNormal target Γ' (.bits (target.widenWidth n)) b →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' (.bits (target.widenWidth n)) r)
        cont →
      (toTFlat (onBits n a b cont) Γ'.length Δ.length).isLegal target Γ' Δ = true)
    (hF : ∀ f, P (.float f) →
      ∀ {Γ'} (a b : Arg K (.float f)) (cont : Arg K (.float f) → Expr K KL rs),
      ArgNormal target Γ' (.float f) a → ArgNormal target Γ' (.float f) b →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' (.float f) r) cont →
      (toTFlat (onFloat f a b cont) Γ'.length Δ.length).isLegal target Γ' Δ = true) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, P t →
      (xs ys : Tup (Arg K) (target.legalTys t)) → (rawRhs : Option (Arg (LVar target K) t)) →
      ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat
        (legalBinTree target mkCode vecSupported onBool onBits onFloat uniformImmRhs t xs ys rawRhs
        k)
        Γ.length Δ.length).isLegal target Γ Δ = true
  | .bool, Γ, hP, (a, ()), (b, ()), _, hxs, hys, k, hk =>
    hB hP a b _ hxs.1 hys.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .bits n, Γ, hP, (a, ()), (b, ()), _, hxs, hys, k, hk =>
    hBi n hP a b _ hxs.1 hys.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .float f, Γ, hP, (a, ()), (b, ()), _, hxs, hys, k, hk =>
    hF f hP a b _ hxs.1 hys.1 fun Γ' r hExt hr => hk Γ' (r, ()) hExt ⟨hr, trivial⟩
  | .pair t1 t2, Γ, hP, xs, ys, rawRhs, hxs, hys, k, hk => by
    obtain ⟨hP1, hP2⟩ := hP_pair t1 t2 hP
    dsimp only [legalBinTree]
    refine dite_isLegal (fun hp => ?_) (fun hnp => ?_)
    · have hxs' := ArgsNormal_packedToTup hp hxs
      have hys' := ArgsNormal_packedToTup hp hys
      have hscalar : (toTFlat (
          splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
          splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
          legalBinTree.goS target onBool onBits onFloat (.pair t1 t2) fx fy fun fres =>
            packLeavesToLegal target (.pair t1 t2) fres k) Γ.length Δ.length).isLegal target Γ Δ =
              true := by
        refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs hxs fun Γ1 fx hExt1 hfx => ?_
        refine splitLegalToLeaves_isLegal target (.pair t1 t2) ys (hys.mono hExt1) fun Γ2 fy hExt2
          hfy => ?_
        have h12 := hExt1.trans hExt2
        have hgoS : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, P u →
            (fxu fyu : Tup (Arg K) (target.leafTys u)) →
            ArgsNormal target Γ' fxu → ArgsNormal target Γ' fyu →
            ∀ {cont : Tup (Arg K) (target.leafTys u) → Expr K KL rs},
            IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
            (toTFlat (legalBinTree.goS target onBool onBits onFloat u fxu fyu cont) Γ'.length
              Δ.length).isLegal target Γ' Δ = true := by
          intro u
          induction u with
          | bool =>
            intro Γ' hPu (a, ()) (b, ()) ha hb cont hcont
            exact hB hPu a b _ ha.1 hb.1 fun Γ'' r hExt hr => hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | bits n =>
            intro Γ' hPu (a, ()) (b, ()) ha hb cont hcont
            exact hBi n hPu a b _ ha.1 hb.1 fun Γ'' r hExt hr =>
              hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | float f =>
            intro Γ' hPu (a, ()) (b, ()) ha hb cont hcont
            exact hF f hPu a b _ ha.1 hb.1 fun Γ'' r hExt hr =>
              hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
          | pair u1 u2 ih1 ih2 =>
            intro Γ' hPu fxu fyu hfxu hfyu cont hcont
            obtain ⟨hPu1, hPu2⟩ := hP_pair u1 u2 hPu
            obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
            obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit hfyu
            refine ih1 hPu1 _ _ hx1 hy1 fun Γa r1 hExta hr1 => ?_
            exact ih2 hPu2 _ _ (hx2.mono hExta) (hy2.mono hExta) fun Γb r2 hExtb hr2 =>
              hcont Γb (tupAppend r1 r2) (hExta.trans hExtb)
                (ArgsNormal_tupAppend (hr1.mono hExtb) hr2)
        refine hgoS (.pair t1 t2) hP fx fy (hfx.mono hExt2) hfy fun Γ3 fres hExt3 hfres => ?_
        exact packLeavesToLegal_isLegal target (.pair t1 t2) fres hfres
          fun Γ4 res hExt4 hres => hk Γ4 res ((h12.trans hExt3).trans hExt4) hres
      by_cases hvs :
        vecSupported (.pair t1 t2)
        (checkUniformImmShift (.pair t1 t2) (mkCode (.pair t1 t2)) (packedToTup hp ys).1) = true
      · rw [ite_eq_left hvs]
        have hunif : isUniformImmShift (mkCode (.pair t1 t2))
            (idxArg Γ.length (packedToTup hp xs).1, idxArg Γ.length (packedToTup hp ys).1, ()) =
            checkUniformImmShift (.pair t1 t2) (mkCode (.pair t1 t2)) (packedToTup hp ys).1 :=
          isUniformImmShift_idxArgs_eq (.pair t1 t2) (mkCode (.pair t1 t2)) Γ.length _ _
        have hcode : target.isLegalOp (mkCode (.pair t1 t2))
            (isUniformImmShift (mkCode (.pair t1 t2))
              (idxArg Γ.length (packedToTup hp xs).1, idxArg Γ.length (packedToTup hp ys).1, ())) =
              true := by
          rw [hunif]; exact hvecOp t1 t2 _ hP hp hvs
        refine isLegal_let_op2_normal target (mkCode (.pair t1 t2)) (packedToTup hp xs).1
          (packedToTup hp ys).1 _
          (hmkNe _) hcode hxs'.1 hys'.1 hp ?_
        exact hk _ (tupToPacked hp (.var Γ.length, ())) (CtxExtends.cons _ _)
          (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ hp, trivial⟩)
      · rw [ite_eq_right hvs]
        cases opShiftKind (mkCode (.pair t1 t2)) with
        | none => dsimp only; exact hscalar
        | some b =>
          cases hrr : rawRhs with
          | none => cases b <;> (dsimp only; exact hscalar)
          | some r =>
            cases r with
            | var _ => cases b <;> (dsimp only; exact hscalar)
            | imm c =>
              cases b with
              | true =>
                dsimp only
                cases hus : uniformShiftLeaf? (.pair t1 t2) c with
                | none => dsimp only; exact hscalar
                | some p =>
                  rcases p with ⟨w, s⟩
                  dsimp only
                  by_cases hs0 : (s == 0) = true
                  · simp only [hs0, ↓reduceIte]
                    exact hk Γ (tupToPacked hp (packedToTup hp xs)) (CtxExtends.refl Γ)
                      (ArgsNormal_tupToPacked hp hxs')
                  · have hs0f : (s == 0) = false := Bool.eq_false_iff.mpr hs0
                    simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                    by_cases hsup :
                      target.vecIntOpSupported (.rotr (.pair t1 t2)) (.pair t1 t2) true = true
                    · simp only [hsup, ↓reduceIte]
                      have husR :=
                        uniformShiftLeaf?_splatBits (.pair t1 t2) c (BitVec.ofNat w (w - s)) hus
                      have hunifR : isUniformImmShift (.rotr (.pair t1 t2))
                          (idxArg Γ.length (packedToTup hp xs).1,
                            idxArg Γ.length
                            (.imm (splatBits w (BitVec.ofNat w (w - s)) (.pair t1 t2))),
                            ()) = true := by
                        dsimp only [idxArg, isUniformImmShift]; rw [husR]; rfl
                      refine isLegal_let_op2_normal target (.rotr (.pair t1 t2))
                        (packedToTup hp xs).1 (.imm _) _ rfl
                        (by rw [hunifR]; exact isLegalOp_of_and2 hp hsup rfl) hxs'.1 hp hp ?_
                      exact hk _ (tupToPacked hp (.var Γ.length, ())) (CtxExtends.cons _ _)
                        (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ hp, trivial⟩)
                    · have hsupf :
                        target.vecIntOpSupported (.rotr (.pair t1 t2)) (.pair t1 t2) true = false :=
                        Bool.eq_false_iff.mpr hsup
                      simp only [hsupf, Bool.false_eq_true, ↓reduceIte]
                      exact hscalar
              | false =>
                dsimp only
                cases hus : uniformShiftLeaf? (.pair t1 t2) c with
                | none => dsimp only; exact hscalar
                | some p =>
                  rcases p with ⟨w, s⟩
                  dsimp only
                  by_cases hs0 : (s == 0) = true
                  · simp only [hs0, ↓reduceIte]
                    exact hk Γ (tupToPacked hp (packedToTup hp xs)) (CtxExtends.refl Γ)
                      (ArgsNormal_tupToPacked hp hxs')
                  · have hs0f : (s == 0) = false := Bool.eq_false_iff.mpr hs0
                    simp only [hs0f, Bool.false_eq_true, ↓reduceIte]
                    by_cases hsup :
                      (target.vecIntOpSupported (.rotr (.pair t1 t2)) (.pair t1 t2) true &&
                          target.vecIntOpSupported (.and (.pair t1 t2)) (.pair t1 t2) false) = true
                    · simp only [hsup, ↓reduceIte]
                      have hsup' := (Bool.and_eq_true _ _).mp hsup
                      have husR :=
                        uniformShiftLeaf?_splatBits (.pair t1 t2) c (BitVec.ofNat w (w - s)) hus
                      have hunifR : isUniformImmShift (.rotr (.pair t1 t2))
                          (idxArg Γ.length (packedToTup hp xs).1,
                            idxArg Γ.length
                            (.imm (splatBits w (BitVec.ofNat w (w - s)) (.pair t1 t2))),
                            ()) = true := by
                        dsimp only [idxArg, isUniformImmShift]; rw [husR]; rfl
                      refine isLegal_let_op2_normal target (.rotr (.pair t1 t2))
                        (packedToTup hp xs).1 (.imm _) _ rfl
                        (by rw [hunifR]; exact isLegalOp_of_and2 hp hsup'.1 rfl) hxs'.1 hp hp ?_
                      let Γ1 := (.pair t1 t2, VarKind.normal) :: Γ
                      refine isLegal_let_op2_normal target (.and (.pair t1 t2)) (.var Γ.length)
                        (.imm _) _ rfl
                        (isLegalOp_of_and2 hp hsup'.2 rfl)
                        (ArgNormal.head target Γ hp) hp hp ?_
                      let Γ2 := (.pair t1 t2, VarKind.normal) :: Γ1
                      exact hk Γ2 (tupToPacked hp (.var Γ1.length, ()))
                        ((CtxExtends.cons _ _).trans (CtxExtends.cons _ _))
                        (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ1 hp, trivial⟩)
                    · have hsupf :
                        (target.vecIntOpSupported (.rotr (.pair t1 t2)) (.pair t1 t2) true &&
                          target.vecIntOpSupported (.and (.pair t1 t2)) (.pair t1 t2) false) =
                            false := Bool.eq_false_iff.mpr hsup
                      simp only [hsupf, Bool.false_eq_true, ↓reduceIte]
                      exact hscalar
    · have hf := Bool.eq_false_iff.mpr hnp
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hxs)
      obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hys)
      refine legalBinTree_isLegal target P hP_pair mkCode vecSupported hmkNe hvecOp
        onBool onBits onFloat uniformImmRhs hB hBi hF t1 hP1 _ _ none hx1 hy1 fun Γ1 r1 hExt1 hr1 =>
          ?_
      refine legalBinTree_isLegal target P hP_pair mkCode vecSupported hmkNe hvecOp
        onBool onBits onFloat uniformImmRhs hB hBi hF t2 hP2 _ _ none (hx2.mono hExt1)
          (hy2.mono hExt1) fun Γ2 r2 hExt2 hr2 => ?_
      exact hk Γ2 (tupToSplit hf (tupAppend r1 r2)) (hExt1.trans hExt2)
        (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend (hr1.mono hExt2) hr2))

public theorem legalCmpTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) (o : CmpOp) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t.mask) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalCmpTree target o t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  intro t Γ hsupp xs ys hxs hys k hk
  have leafBool :
    ∀ {Γ' : List (Ty × VarKind)} (a b : Arg K .bool) {cont : Arg K .bool → Expr K KL rs},
      ArgNormal target Γ' .bool a → ArgNormal target Γ' .bool b →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' .bool r) cont →
      (toTFlat (if target.boolCmp then .let_ (op2 (.cmp o .bool) a b) fun (r, ()) => cont (.var r)
        else emitBoolCmp o a b cont) Γ'.length Δ.length).isLegal target Γ' Δ = true := by
    intro Γ' a b cont ha hb hcont
    by_cases hbc : target.boolCmp = true
    · simp only [hbc, ↓reduceIte]
      refine isLegal_let_op2_normal target (.cmp o .bool) a b _ rfl
        (isLegalOp_of_bool hbc rfl) ha hb rfl ?_
      exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)
    · have hbcf : target.boolCmp = false := Bool.eq_false_iff.mpr hbc
      simp only [hbcf, Bool.false_eq_true, ↓reduceIte]
      exact emitBoolCmp_isLegal target o a b ha hb hcont
  have leafBits : ∀ (n : Nat) {Γ' : List (Ty × VarKind)} (a b : Arg K (.bits (target.widenWidth n)))
      {cont : Arg K .bool → Expr K KL rs},
      target.supportsTy (.bits n) = true →
      ArgNormal target Γ' (.bits (target.widenWidth n)) a →
        ArgNormal target Γ' (.bits (target.widenWidth n)) b →
      IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' .bool r) cont →
      (toTFlat (let w := target.widenWidth n
        if n == 0 then cont (.imm (o.evalBits 0#0 0#0))
        else if n == w then .let_ (op2 (.cmp o (.bits w)) a b) fun (r, ()) => cont (.var r)
        else if (match o with | .slt | .sle | .sgt | .sge => true | _ => false) then
          emitSextToW n w a fun sa => emitSextToW n w b fun sb =>
            .let_ (op2 (.cmp o (.bits w)) sa sb) fun (r, ()) => cont (.var r)
        else .let_ (op2 (.cmp o (.bits w)) a b) fun (r, ()) =>
          cont (.var r)) Γ'.length Δ.length).isLegal target Γ' Δ = true := by
    intro n Γ' a b cont hsuppb ha hb hcont
    have hw := widenWidth_mem_of_supports hsuppb
    have hwpos : 0 < target.widenWidth n := (valid_bitWidth_spec hv hw).1
    dsimp only
    by_cases hn0 : (n == 0) = true
    · simp only [hn0, ↓reduceIte]; exact hcont Γ' (.imm _) (CtxExtends.refl Γ') rfl
    · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
      by_cases hnw : (n == target.widenWidth n) = true
      · simp only [hnw, ↓reduceIte]
        refine isLegal_let_op2_normal target (.cmp o (.bits (target.widenWidth n))) a b _ rfl
          (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb rfl ?_
        exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)
      · simp only [hnw, Bool.false_eq_true, ↓reduceIte]
        have huns :
          (toTFlat
          (.let_ (op2 (.cmp o (.bits (target.widenWidth n))) a b) fun (r, ()) => cont (.var r))
            Γ'.length Δ.length).isLegal target Γ' Δ = true := by
          refine isLegal_let_op2_normal target (.cmp o (.bits (target.widenWidth n))) a b _ rfl
            (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl) ha hb rfl ?_
          exact hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)
        have hsgn : (toTFlat (emitSextToW n (target.widenWidth n) a fun sa =>
            emitSextToW n (target.widenWidth n) b fun sb =>
            .let_ (op2 (.cmp o (.bits (target.widenWidth n))) sa sb) fun (r, ()) => cont (.var r))
            Γ'.length Δ.length).isLegal target Γ' Δ = true := by
          refine emitSextToW_isLegal target hw a ha fun Γ1 sa hExt1 hsa => ?_
          refine emitSextToW_isLegal target hw b (hb.mono hExt1) fun Γ2 sb hExt2 hsb => ?_
          refine isLegal_let_op2_normal target (.cmp o (.bits (target.widenWidth n))) sa sb _ rfl
            (isLegalOp_of_and2 (decide_eq_true hw) (decide_eq_true hwpos) rfl)
            (hsa.mono hExt2) hsb rfl ?_
          exact hcont _ (.var Γ2.length) ((hExt1.trans hExt2).trans (CtxExtends.cons _ _))
            (ArgNormal.head target Γ2 rfl)
        exact ite_isLegal (fun _ => hsgn) (fun _ => huns)
  have hgoMask : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, target.supportsTy u = true →
      (fxu fyu : Tup (Arg K) (target.leafTys u)) → ArgsNormal target Γ' fxu →
        ArgsNormal target Γ' fyu →
      ∀ {cont : Tup (Arg K) (target.leafTys u.mask) → Expr K KL rs},
      IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
      (toTFlat (legalCmpTree.goMask target o u fxu fyu cont) Γ'.length Δ.length).isLegal target Γ'
        Δ = true := by
    intro u
    induction u with
    | bool =>
      intro Γ' _ (a, ()) (b, ()) ha hb cont hcont
      exact leafBool a b ha.1 hb.1 fun Γ'' r hExt hr => hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
    | bits n =>
      intro Γ' hPu (a, ()) (b, ()) ha hb cont hcont
      exact leafBits n a b hPu ha.1 hb.1 fun Γ'' r hExt hr => hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
    | float f =>
      intro Γ' hPu (a, ()) (b, ()) ha hb cont hcont
      have hf : f ∈ target.floatFmts :=
        (by simpa [LegalTarget.supportsTy] using hPu : f ∈ target.floatFmts ∧ f.width ≤ 64).1
      have ⟨hfw, _⟩ := valid_float_spec hv hf
      have ⟨hfwpos, _, _⟩ := valid_bitWidth_spec hv hfw
      have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
      have hlegFw : target.isLegalTy (.bits f.width) = true := isLegalTy_bits hfw
      dsimp only [legalCmpTree.goMask]
      refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) a _ rfl
        (isLegalOp_of_and3 hlegF hlegFw rfl rfl) ha.1 hlegFw ?_
      let Γ1 := (.bits f.width, VarKind.normal) :: Γ'
      have hExt1 : CtxExtends Γ' Γ1 := CtxExtends.cons _ _
      refine isLegal_let_op1_normal target (.bitcast (.float f) (.bits f.width) rfl) b _ rfl
        (isLegalOp_of_and3 hlegF hlegFw rfl rfl) (hb.1.mono hExt1) hlegFw ?_
      let Γ2 := (.bits f.width, VarKind.normal) :: Γ1
      have hExt2 : CtxExtends Γ' Γ2 := hExt1.trans (CtxExtends.cons _ _)
      refine isLegal_let_op2_normal target (.cmp o (.bits f.width)) (.var Γ'.length)
        (.var Γ1.length) _ rfl
        (isLegalOp_of_and2 (decide_eq_true hfw) (decide_eq_true hfwpos) rfl)
        ((ArgNormal.head target Γ' hlegFw).mono (CtxExtends.cons _ _))
        (ArgNormal.head target Γ1 hlegFw) rfl ?_
      exact hcont _ (.var Γ2.length, ()) (hExt2.trans (CtxExtends.cons _ _))
        ⟨ArgNormal.head target Γ2 rfl, trivial⟩
    | pair u1 u2 ih1 ih2 =>
      intro Γ' hPu fxu fyu hfxu hfyu cont hcont
      simp only [LegalTarget.supportsTy, Bool.and_eq_true] at hPu
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
      obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit hfyu
      refine ih1 hPu.1 _ _ hx1 hy1 fun Γa m1 hExta hm1 => ?_
      exact ih2 hPu.2 _ _ (hx2.mono hExta) (hy2.mono hExta) fun Γb m2 hExtb hm2 =>
        hcont Γb (tupAppend m1 m2) (hExta.trans hExtb) (ArgsNormal_tupAppend (hm1.mono hExtb) hm2)
  cases t with
  | bool | bits _ | float _ => exact hgoMask _ hsupp xs ys hxs hys hk
  | pair t1 t2 =>
    dsimp only [legalCmpTree]
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs hxs fun Γ1 fx hExt1 hfx => ?_
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) ys (hys.mono hExt1) fun Γ2 fy hExt2
      hfy => ?_
    have h12 := hExt1.trans hExt2
    refine hgoMask (.pair t1 t2) hsupp fx fy (hfx.mono hExt2) hfy fun Γ3 mres hExt3 hmres => ?_
    exact packLeavesToLegal_isLegal target (Ty.mask (.pair t1 t2)) mres hmres
      fun Γ4 res hExt4 hres => hk Γ4 res ((h12.trans hExt3).trans hExt4) hres

public theorem legalFCmpTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (o : FCmpOp) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t.mask) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalFCmpTree target o t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true := by
  intro t Γ hsupp xs ys hxs hys k hk
  have hgoFCmp : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, target.supportsTy u = true →
      (fxu fyu : Tup (Arg K) (target.leafTys u)) → ArgsNormal target Γ' fxu →
        ArgsNormal target Γ' fyu →
      ∀ {cont : Tup (Arg K) (target.leafTys u.mask) → Expr K KL rs},
      IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
      (toTFlat (legalFCmpTree.goFCmp target o u fxu fyu cont) Γ'.length Δ.length).isLegal target
        Γ' Δ = true := by
    intro u
    induction u with
    | bool | bits _ =>
      intro Γ' _ _ _ _ _ cont hcont
      exact hcont Γ' (.imm false, ()) (CtxExtends.refl Γ') ⟨rfl, trivial⟩
    | float f =>
      intro Γ' hPu (a, ()) (b, ()) ha hb cont hcont
      have hfp : f ∈ target.floatFmts :=
        (by simpa [LegalTarget.supportsTy] using hPu : f ∈ target.floatFmts ∧ f.width ≤ 64).1
      refine isLegal_let_op2_normal target (.fcmp o (.float f)) a b _ rfl
        (isLegalOp_of_bool (decide_eq_true hfp) rfl) ha.1 hb.1 rfl ?_
      exact hcont _ (.var Γ'.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ' rfl, trivial⟩
    | pair u1 u2 ih1 ih2 =>
      intro Γ' hPu fxu fyu hfxu hfyu cont hcont
      simp only [LegalTarget.supportsTy, Bool.and_eq_true] at hPu
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
      obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit hfyu
      refine ih1 hPu.1 _ _ hx1 hy1 fun Γa m1 hExta hm1 => ?_
      exact ih2 hPu.2 _ _ (hx2.mono hExta) (hy2.mono hExta) fun Γb m2 hExtb hm2 =>
        hcont Γb (tupAppend m1 m2) (hExta.trans hExtb) (ArgsNormal_tupAppend (hm1.mono hExtb) hm2)
  cases t with
  | bool | bits _ | float _ => exact hgoFCmp _ hsupp xs ys hxs hys hk
  | pair t1 t2 =>
    dsimp only [legalFCmpTree]
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs hxs fun Γ1 fx hExt1 hfx => ?_
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) ys (hys.mono hExt1) fun Γ2 fy hExt2
      hfy => ?_
    have h12 := hExt1.trans hExt2
    refine hgoFCmp (.pair t1 t2) hsupp fx fy (hfx.mono hExt2) hfy fun Γ3 mres hExt3 hmres => ?_
    exact packLeavesToLegal_isLegal target (Ty.mask (.pair t1 t2)) mres hmres
      fun Γ4 res hExt4 hres => hk Γ4 res ((h12.trans hExt3).trans hExt4) hres

private theorem selectBoolLeaf_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ' : List (Ty × VarKind)} (c' a b : Arg K .bool) {cont : Arg K .bool → Expr K KL rs}
    (hc' : ArgNormal target Γ' .bool c') (ha : ArgNormal target Γ' .bool a)
    (hb : ArgNormal target Γ' .bool b)
    (hcont : IsLegalCont target Γ' Δ (fun Γ'' r => ArgNormal target Γ'' .bool r) cont) :
    (toTFlat
      (if target.boolSelect then .let_ (op3 (.select .bool) c' a b) fun (r, ()) => cont (.var r)
      else emitBoolSelect c' a b cont) Γ'.length Δ.length).isLegal target Γ' Δ = true :=
  ite_isLegal
    (fun hbs =>
      isLegal_let_op3_normal target (.select .bool) c' a b _ rfl
        (isLegalOp_of_bool hbs rfl) hc' ha hb rfl
        (hcont _ (.var Γ'.length) (CtxExtends.cons _ _) (ArgNormal.head target Γ' rfl)))
    (fun _ => emitBoolSelect_isLegal target c' a b hc' ha hb hcont)

public theorem legalSelectTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    {Γ : List (Ty × VarKind)} (c : Arg K .bool) (hc : ArgNormal target Γ .bool c) :
    ∀ (t : Ty), target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalSelectTree target c t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true :=
        by
  intro t hsupp xs ys hxs hys k hk
  have hgoSel : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, target.supportsTy u = true →
      CtxExtends Γ Γ' →
      (fxu fyu : Tup (Arg K) (target.leafTys u)) → ArgsNormal target Γ' fxu →
        ArgsNormal target Γ' fyu →
      ∀ {cont : Tup (Arg K) (target.leafTys u) → Expr K KL rs},
      IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
      (toTFlat (legalSelectTree.goSel target c u fxu fyu cont) Γ'.length Δ.length).isLegal target
        Γ' Δ = true := by
    intro u
    induction u with
    | bool =>
      intro Γ' _ hExt' (a, ()) (b, ()) ha hb cont hcont
      exact selectBoolLeaf_isLegal target c a b (hc.mono hExt') ha.1 hb.1 fun Γ'' r hExt hr =>
        hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
    | bits n =>
      intro Γ' hPu hExt' (a, ()) (b, ()) ha hb cont hcont
      have hw := widenWidth_mem_of_supports hPu
      have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
      refine isLegal_let_op3_normal target (.select (.bits (target.widenWidth n))) c a b _ rfl
        (isLegalOp_of_bool (decide_eq_true hw) rfl) (hc.mono hExt') ha.1 hb.1 hlegW ?_
      exact hcont _ (.var Γ'.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ' hlegW, trivial⟩
    | float f =>
      intro Γ' hPu hExt' (a, ()) (b, ()) ha hb cont hcont
      have hf : f ∈ target.floatFmts :=
        (by simpa [LegalTarget.supportsTy] using hPu : f ∈ target.floatFmts ∧ f.width ≤ 64).1
      have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
      refine isLegal_let_op3_normal target (.select (.float f)) c a b _ rfl
        (isLegalOp_of_bool (decide_eq_true hf) rfl) (hc.mono hExt') ha.1 hb.1 hlegF ?_
      exact hcont _ (.var Γ'.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ' hlegF, trivial⟩
    | pair u1 u2 ih1 ih2 =>
      intro Γ' hPu hExt' fxu fyu hfxu hfyu cont hcont
      simp only [LegalTarget.supportsTy, Bool.and_eq_true] at hPu
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
      obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit hfyu
      refine ih1 hPu.1 hExt' _ _ hx1 hy1 fun Γa r1 hExta hr1 => ?_
      exact ih2 hPu.2 (hExt'.trans hExta) _ _ (hx2.mono hExta) (hy2.mono hExta) fun Γb r2 hExtb
        hr2 =>
        hcont Γb (tupAppend r1 r2) (hExta.trans hExtb) (ArgsNormal_tupAppend (hr1.mono hExtb) hr2)
  cases t with
  | bool | bits _ | float _ => exact hgoSel _ hsupp (CtxExtends.refl Γ) xs ys hxs hys hk
  | pair t1 t2 =>
    dsimp only [legalSelectTree]
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs hxs fun Γ1 fx hExt1 hfx => ?_
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) ys (hys.mono hExt1) fun Γ2 fy hExt2
      hfy => ?_
    have h12 := hExt1.trans hExt2
    refine hgoSel (.pair t1 t2) hsupp h12 fx fy (hfx.mono hExt2) hfy fun Γ3 fres hExt3 hfres => ?_
    exact packLeavesToLegal_isLegal target (.pair t1 t2) fres hfres
      fun Γ4 res hExt4 hres => hk Γ4 res ((h12.trans hExt3).trans hExt4) hres

public theorem legalBlendTree_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty} :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (ms : Tup (Arg K) (target.legalTys t.mask)) → (xs ys : Tup (Arg K) (target.legalTys t)) →
      ArgsNormal target Γ ms → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalBlendTree target t ms xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true :=
        by
  intro t Γ hsupp ms xs ys hms hxs hys k hk
  have hgoBlend : ∀ (u : Ty) {Γ' : List (Ty × VarKind)}, target.supportsTy u = true →
      (fmu : Tup (Arg K) (target.leafTys u.mask)) → (fxu fyu : Tup (Arg K) (target.leafTys u)) →
      ArgsNormal target Γ' fmu → ArgsNormal target Γ' fxu → ArgsNormal target Γ' fyu →
      ∀ {cont : Tup (Arg K) (target.leafTys u) → Expr K KL rs},
      IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) cont →
      (toTFlat (legalBlendTree.goBlend target u fmu fxu fyu cont) Γ'.length Δ.length).isLegal
        target Γ' Δ = true := by
    intro u
    induction u with
    | bool =>
      intro Γ' _ (c, ()) (a, ()) (b, ()) hc ha hb cont hcont
      exact selectBoolLeaf_isLegal target c a b hc.1 ha.1 hb.1 fun Γ'' r hExt hr =>
        hcont Γ'' (r, ()) hExt ⟨hr, trivial⟩
    | bits n =>
      intro Γ' hPu (c, ()) (a, ()) (b, ()) hc ha hb cont hcont
      have hw := widenWidth_mem_of_supports hPu
      have hlegW : target.isLegalTy (.bits (target.widenWidth n)) = true := isLegalTy_bits hw
      refine isLegal_let_op3_normal target (.select (.bits (target.widenWidth n))) c a b _ rfl
        (isLegalOp_of_bool (decide_eq_true hw) rfl) hc.1 ha.1 hb.1 hlegW ?_
      exact hcont _ (.var Γ'.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ' hlegW, trivial⟩
    | float f =>
      intro Γ' hPu (c, ()) (a, ()) (b, ()) hc ha hb cont hcont
      have hf : f ∈ target.floatFmts :=
        (by simpa [LegalTarget.supportsTy] using hPu : f ∈ target.floatFmts ∧ f.width ≤ 64).1
      have hlegF : target.isLegalTy (.float f) = true := isLegalTy_float hf
      refine isLegal_let_op3_normal target (.select (.float f)) c a b _ rfl
        (isLegalOp_of_bool (decide_eq_true hf) rfl) hc.1 ha.1 hb.1 hlegF ?_
      exact hcont _ (.var Γ'.length, ()) (CtxExtends.cons _ _)
        ⟨ArgNormal.head target Γ' hlegF, trivial⟩
    | pair u1 u2 ih1 ih2 =>
      intro Γ' hPu fmu fxu fyu hfmu hfxu hfyu cont hcont
      simp only [LegalTarget.supportsTy, Bool.and_eq_true] at hPu
      obtain ⟨hm1, hm2⟩ := ArgsNormal_tupSplit hfmu
      obtain ⟨hx1, hx2⟩ := ArgsNormal_tupSplit hfxu
      obtain ⟨hy1, hy2⟩ := ArgsNormal_tupSplit hfyu
      refine ih1 hPu.1 _ _ _ hm1 hx1 hy1 fun Γa r1 hExta hr1 => ?_
      exact ih2 hPu.2 _ _ _ (hm2.mono hExta) (hx2.mono hExta) (hy2.mono hExta) fun Γb r2 hExtb
        hr2 =>
        hcont Γb (tupAppend r1 r2) (hExta.trans hExtb) (ArgsNormal_tupAppend (hr1.mono hExtb) hr2)
  cases t with
  | bool | bits _ | float _ => exact hgoBlend _ hsupp ms xs ys hms hxs hys hk
  | pair t1 t2 =>
    dsimp only [legalBlendTree]
    refine splitLegalToLeaves_isLegal target (Ty.mask (.pair t1 t2)) ms hms fun Γ1 fm hExt1 hfm =>
      ?_
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) xs (hxs.mono hExt1) fun Γ2 fx hExt2
      hfx => ?_
    have h12 := hExt1.trans hExt2
    refine splitLegalToLeaves_isLegal target (.pair t1 t2) ys (hys.mono h12) fun Γ3 fy hExt3 hfy =>
      ?_
    have h13 := h12.trans hExt3
    refine hgoBlend (.pair t1 t2) hsupp fm fx fy
      (hfm.mono (hExt2.trans hExt3)) (hfx.mono hExt3) hfy fun Γ4 fres hExt4 hfres => ?_
    exact packLeavesToLegal_isLegal target (.pair t1 t2) fres hfres
      fun Γ5 res hExt5 hres => hk Γ5 res ((h13.trans hExt4).trans hExt5) hres

public theorem legalShufd_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths) (imm : BitVec 8) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalShufd target imm t xs k) Γ.length Δ.length).isLegal target Γ Δ = true
  | t, Γ, ht, xs, hxs, k, hk => by
    have h8 := valid_mem8 hv
    have hsc : ∀ {Γ' : List (Ty × VarKind)} (ys : Tup (Arg K) (target.legalTys t)),
        ArgsNormal target Γ' ys →
          IsLegalCont target Γ' Δ (fun Γ'' res => ArgsNormal target Γ'' res) k →
        (toTFlat (legalSimdScalar128 target (fun a0 a1 a2 a3 _ _ _ _ cont =>
          let (r0, r1, r2, r3) := scalarShufd128 imm a0 a1 a2 a3; cont r0 r1 r2 r3) t ys ys k)
            Γ'.length Δ.length).isLegal target Γ' Δ = true := by
      intro Γ' ys hys hk'
      refine legalSimdScalar128_isLegal target hv h32 _
        (fun {Γa} a0 a1 a2 a3 _ _ _ _ cont ha0 ha1 ha2 ha3 _ _ _ _ hcont => ?_)
        t ht ys ys hys hys hk'
      have ⟨hr0, hr1, hr2, hr3⟩ := ArgNormal_scalarShufd128 target imm a0 a1 a2 a3 ha0 ha1 ha2 ha3
      exact hcont Γa _ _ _ _ (CtxExtends.refl Γa) hr0 hr1 hr2 hr3
    cases t with
    | bool | bits _ | float _ =>
      dsimp only [legalShufd]
      exact ite_isLegal (fun _ => hk Γ xs (CtxExtends.refl Γ) hxs) (fun _ => hsc xs hxs hk)
    | pair a b =>
      dsimp only [legalShufd]
      refine ite_isLegal (fun _ => hk Γ xs (CtxExtends.refl Γ) hxs) fun hsz => ?_
      have hszt : simd128Ok (.pair a b) = true := by
        cases h : simd128Ok (.pair a b) <;> simp_all
      have ⟨hsz0, hmod⟩ : ((a.pair b).size != 0) = true ∧ ((a.pair b).size % 128 == 0) = true := by
        simpa [simd128Ok, Bool.and_eq_true] using hszt
      refine dite_isLegal (fun hp => ?_) (fun hnp => ?_)
      · by_cases hsup : target.vecIntOpSupported (.shufd (.pair a b) imm) (.pair a b) false = true
        · simp only [hsup, ↓reduceIte]
          have hxs' := ArgsNormal_packedToTup hp hxs
          refine isLegal_let_op1_normal target (.shufd (.pair a b) imm) (packedToTup hp xs).1 _
            rfl (isLegalOp_of_and4 hp hsz0 hmod hsup rfl) hxs'.1 hp ?_
          exact hk _ (tupToPacked hp (.var Γ.length, ())) (CtxExtends.cons _ _)
            (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ hp, trivial⟩)
        · have hsupf :
            target.vecIntOpSupported (.shufd (.pair a b) imm) (.pair a b) false = false :=
            Bool.eq_false_iff.mpr hsup
          simp only [hsupf, Bool.false_eq_true, ↓reduceIte]
          exact hsc xs hxs hk
      · have hf := Bool.eq_false_iff.mpr hnp
        by_cases hab :
          (a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0) = true
        · simp only [hab, ↓reduceIte]
          simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
          obtain ⟨xa, xb⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hxs)
          refine legalShufd_isLegal target hv h32 imm a ht.1 _ xa fun Γ1 ra hExt1 hra => ?_
          refine legalShufd_isLegal target hv h32 imm b ht.2 _ (xb.mono hExt1) fun Γ2 rb hExt2
            hrb => ?_
          exact hk Γ2 (tupToSplit hf (tupAppend ra rb)) (hExt1.trans hExt2)
            (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend (hra.mono hExt2) hrb))
        · have habf :
            (a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0) = false :=
            Bool.eq_false_iff.mpr hab
          simp only [habf, Bool.false_eq_true, ↓reduceIte]
          exact hsc xs hxs hk

private theorem legalSimdBin_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths)
    (mkCode : (u : Ty) → OpCode [u, u] [u]) (hnp : ∀ u, (mkCode u).isPackBridge = false)
    (hop : ∀ a b, target.keepsPacked (.pair a b) = true →
      ((a.pair b).size != 0) = true → ((a.pair b).size % 128 == 0) = true →
      target.vecIntOpSupported (mkCode (.pair a b)) (.pair a b) false = true →
      ∀ u, target.isLegalOp (mkCode (.pair a b)) u = true)
    (on128 : Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 →
      Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 →
      (Arg K i32 → Arg K i32 → Arg K i32 → Arg K i32 → Expr K KL rs) → Expr K KL rs)
    (hon128 : ∀ {Γa} (a0 a1 a2 a3 b0 b1 b2 b3 : Arg K i32) cont,
      ArgNormal target Γa i32 a0 → ArgNormal target Γa i32 a1 →
      ArgNormal target Γa i32 a2 → ArgNormal target Γa i32 a3 →
      ArgNormal target Γa i32 b0 → ArgNormal target Γa i32 b1 →
      ArgNormal target Γa i32 b2 → ArgNormal target Γa i32 b3 →
      (∀ Γb r0 r1 r2 r3, CtxExtends Γa Γb →
        ArgNormal target Γb i32 r0 → ArgNormal target Γb i32 r1 →
        ArgNormal target Γb i32 r2 → ArgNormal target Γb i32 r3 →
        (toTFlat (cont r0 r1 r2 r3) Γb.length Δ.length).isLegal target Γb Δ = true) →
      (toTFlat (on128 a0 a1 a2 a3 b0 b1 b2 b3 cont) Γa.length Δ.length).isLegal target Γa Δ = true)
    (legalFn : (t : Ty) → Tup (Arg K) (target.legalTys t) → Tup (Arg K) (target.legalTys t) →
      (Tup (Arg K) (target.legalTys t) → Expr K KL rs) → Expr K KL rs)
    (hbase : ∀ t, (∀ a b, t ≠ .pair a b) → ∀ xs ys k,
      legalFn t xs ys k = if !simd128Ok t then k xs else legalSimdScalar128 target on128 t xs ys k)
    (hpair : ∀ a b xs ys k,
      legalFn (.pair a b) xs ys k =
        if !simd128Ok (.pair a b) then k xs
        else if h : target.keepsPacked (.pair a b) then
          let xs' := packedToTup h xs
          let ys' := packedToTup h ys
          if target.vecIntOpSupported (mkCode (.pair a b)) (.pair a b) false then
            .let_ (op2 (mkCode (.pair a b)) xs'.1 ys'.1) fun (r, ()) =>
              k (tupToPacked h (.var r, ()))
          else legalSimdScalar128 target on128 (.pair a b) xs ys k
        else if a.size != 0 && a.size % 128 == 0 && b.size != 0 && b.size % 128 == 0 then
          let hf := Bool.eq_false_iff.mpr h
          let (xa, xb) := tupSplit (splitToTup hf xs)
          let (ya, yb) := tupSplit (splitToTup hf ys)
          legalFn a xa ya fun ra => legalFn b xb yb fun rb =>
            k (tupToSplit hf (tupAppend ra rb))
        else legalSimdScalar128 target on128 (.pair a b) xs ys k) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalFn t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true
  | t, Γ, ht, xs, ys, hxs, hys, k, hk => by
    have hsc := legalSimdScalar128_isLegal target hv h32 on128 hon128 t ht xs ys hxs hys hk
    cases t with
    | bool =>
      rw [hbase .bool (fun _ _ h => by cases h)]
      exact ite_isLegal (fun _ => hk Γ xs (CtxExtends.refl Γ) hxs) (fun _ => hsc)
    | bits n =>
      rw [hbase (.bits n) (fun _ _ h => by cases h)]
      exact ite_isLegal (fun _ => hk Γ xs (CtxExtends.refl Γ) hxs) (fun _ => hsc)
    | float f =>
      rw [hbase (.float f) (fun _ _ h => by cases h)]
      exact ite_isLegal (fun _ => hk Γ xs (CtxExtends.refl Γ) hxs) (fun _ => hsc)
    | pair a b =>
      rw [hpair]
      refine ite_isLegal (fun _ => hk Γ xs (CtxExtends.refl Γ) hxs) fun hsz => ?_
      have hszt : simd128Ok (.pair a b) = true := by
        cases h : simd128Ok (.pair a b) <;> simp_all
      have ⟨hsz0, hmod⟩ : ((a.pair b).size != 0) = true ∧ ((a.pair b).size % 128 == 0) = true := by
        simpa [simd128Ok, Bool.and_eq_true] using hszt
      refine dite_isLegal (fun hp => ?_) (fun hnotp => ?_)
      · refine ite_isLegal (fun hsup => ?_) (fun _ => hsc)
        refine isLegal_let_op2_normal target (mkCode (.pair a b))
          (packedToTup hp xs).1 (packedToTup hp ys).1 _ (hnp _)
          (hop a b hp hsz0 hmod hsup _)
          (ArgsNormal_packedToTup hp hxs).1 (ArgsNormal_packedToTup hp hys).1 hp ?_
        exact hk _ (tupToPacked hp (.var Γ.length, ())) (CtxExtends.cons _ _)
          (ArgsNormal_tupToPacked hp ⟨ArgNormal.head target Γ hp, trivial⟩)
      · have hf := Bool.eq_false_iff.mpr hnotp
        refine ite_isLegal (fun _ => ?_) (fun _ => hsc)
        simp only [LegalTarget.supportsTy, Bool.and_eq_true] at ht
        obtain ⟨xa, xb⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hxs)
        obtain ⟨ya, yb⟩ := ArgsNormal_tupSplit (ArgsNormal_splitToTup hf hys)
        refine legalSimdBin_isLegal target hv h32 mkCode hnp hop on128 hon128 legalFn hbase hpair
          a ht.1 _ _ xa ya fun Γ1 ra hExt1 hra => ?_
        refine legalSimdBin_isLegal target hv h32 mkCode hnp hop on128 hon128 legalFn hbase hpair
          b ht.2 _ _ (xb.mono hExt1) (yb.mono hExt1) fun Γ2 rb hExt2 hrb => ?_
        exact hk Γ2 (tupToSplit hf (tupAppend ra rb)) (hExt1.trans hExt2)
          (ArgsNormal_tupToSplit hf (ArgsNormal_tupAppend (hra.mono hExt2) hrb))

public theorem legalBlendw_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths) (imm : BitVec 8) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalBlendw target imm t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  legalSimdBin_isLegal target hv h32 (fun u => .blendw u imm) (fun _ => rfl)
    (fun _ _ hp hsz0 hmod hsup _ => isLegalOp_of_and4 hp hsz0 hmod hsup rfl)
    (scalarBlendw128 imm)
    (fun a0 a1 a2 a3 b0 b1 b2 b3 _ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hcont =>
      scalarBlendw128_isLegal target h32 imm a0 a1 a2 a3 b0 b1 b2 b3
        ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hcont)
    (legalBlendw target imm)
    (fun | .bool | .bits _ | .float _ => fun _ _ _ _ => rfl
         | .pair a b => fun h _ _ _ => absurd rfl (h a b))
    (fun _ _ _ _ _ => rfl)

public theorem legalAlignr_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths) (imm : BitVec 8) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalAlignr target imm t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  legalSimdBin_isLegal target hv h32 (fun u => .alignr u imm) (fun _ => rfl)
    (fun _ _ hp hsz0 hmod hsup _ => isLegalOp_of_and4 hp hsz0 hmod hsup rfl)
    (scalarAlignr128 imm)
    (fun a0 a1 a2 a3 b0 b1 b2 b3 _ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hcont =>
      scalarAlignr128_isLegal target (valid_mem8 hv) h32 imm a0 a1 a2 a3 b0 b1 b2 b3
        ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hcont)
    (legalAlignr target imm)
    (fun | .bool | .bits _ | .float _ => fun _ _ _ _ => rfl
         | .pair a b => fun h _ _ _ => absurd rfl (h a b))
    (fun _ _ _ _ _ => rfl)

public theorem legalShufb_isLegal (target : LegalTarget) {Δ : List (List Ty)} {rs : List Ty}
    (hv : target.valid = true) (h32 : 32 ∈ target.bitWidths) :
    ∀ (t : Ty) {Γ : List (Ty × VarKind)}, target.supportsTy t = true →
      (xs ys : Tup (Arg K) (target.legalTys t)) → ArgsNormal target Γ xs → ArgsNormal target Γ ys →
      {k : Tup (Arg K) (target.legalTys t) → Expr K KL rs} →
      IsLegalCont target Γ Δ (fun Γ' res => ArgsNormal target Γ' res) k →
      (toTFlat (legalShufb target t xs ys k) Γ.length Δ.length).isLegal target Γ Δ = true :=
  legalSimdBin_isLegal target hv h32 .shufb (fun _ => rfl)
    (fun _ _ hp hsz0 hmod hsup _ => isLegalOp_of_and4 hp hsz0 hmod hsup rfl)
    scalarShufb128
    (fun a0 a1 a2 a3 b0 b1 b2 b3 _ ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hcont =>
      scalarShufb128_isLegal target (valid_mem8 hv) h32 a0 a1 a2 a3 b0 b1 b2 b3
        ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 hcont)
    (legalShufb target)
    (fun | .bool | .bits _ | .float _ => fun _ _ _ _ => rfl
         | .pair a b => fun h _ _ _ => absurd rfl (h a b))
    (fun _ _ _ _ _ => rfl)


end LegalIsLegal

end LeanQbe.T
