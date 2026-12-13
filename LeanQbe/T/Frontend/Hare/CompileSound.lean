/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Compile
public import LeanQbe.T.Frontend.Hare.CompileWf
public import LeanQbe.T.Frontend.Hare.CompileCalls
public import LeanQbe.T.Frontend.Hare.CompileSoundOps
public import LeanQbe.T.Frontend.Hare.Sem
public import LeanQbe.T.Frontend.Hare.Lemmas
public import LeanQbe.T.WPLemmas

/-!
# End-to-End Compiler Correctness Proof (`Hare.CompileSound`)

Proves total-correctness preservation from Hare Core PHOAS semantics (`Hare.Sem`)
to `LeanQbe.T.WP` and `LeanQbe.T.ModuleOk` (`<= std3`, `0` sorry, `0` warnings):
- **`Expr.Sim.toT_wp` & `Expr.toT_wp`**: expression-level compiler correctness.
- **`Func.toT_wp` & `Func.toModule_ok`**: standalone closed Hare function correctness.
- **`ClosedModule.toT_ok_with` & `ClosedModule.toT_ok`**: acyclic multi-function module soundness.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Ty Arg Tup TRel Member Sym Cont Env XPost Fn Func ModuleOk vals
  loadVal storeOk storeMem sdivDefined)

/-! ## 1. Defer Unwinding & Main Expression Correctness (`Expr.toT_wp`) -/

private theorem unwindT_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    (hds : ListRel (DeferSim Γ Qret X) dsH dsT) :
    ∀ {n : Nat} {K : Mem 64 → Prop} {next : QExpr QVal Cont rs},
      (∀ m, K m → LeanQbe.T.wp Γ Qret X next m) →
      ∀ {m : Mem 64}, unwind n dsH K m → LeanQbe.T.wp Γ Qret X (unwindT n dsT next) m := by
  induction hds with
  | nil => intro n _ _ hnext _ hw; cases n <;> exact hnext _ hw
  | cons hd _ ih =>
      intro n _ _ hnext _ hw
      cases n with
      | zero => exact hnext _ hw
      | succ _ => exact hd _ _ (fun _ hw' => ih hnext hw') _ hw

private theorem unwindIfNeverT_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    (r : HareTy) {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    (hds : ListRel (DeferSim Γ Qret X) dsH dsT)
    {K : Mem 64 → Prop} {next : QExpr QVal Cont rs}
    (hnext : ∀ m, K m → LeanQbe.T.wp Γ Qret X next m)
    {m : Mem 64} (hw : unwindIfNever r dsH K m) :
    LeanQbe.T.wp Γ Qret X (unwindIfNeverT r dsT next) m := by
  cases r with
  | never =>
      dsimp only [unwindIfNever, unwindIfNeverT] at hw ⊢
      rw [← hds.length_eq]
      exact unwindT_wp hds hnext hw
  | _ => exact hnext m hw

private theorem joinCont_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost} {t : HareTy}
    {Q : Post t} {k : HVar QVal t → QExpr QVal Cont rs} {j : Cont t.toQbeTys}
    (hk : ∀ v x m', VarRel t v x → Q v m' → LeanQbe.T.wp Γ Qret X (k x) m')
    (hj : ∀ xs m', LeanQbe.T.wp Γ Qret X (k (tupVarsToArgs xs)) m' → j xs m') :
    ∀ v xv m', VarRel t v xv → Q v m' → j (vals xv) m' :=
  fun v xv m' hxv hq =>
    hj (vals xv) m' (hk v (tupVarsToArgs (vals xv)) m' (varRel_tupVarsToArgs hxv) hq)

private theorem isNull_decide_eq (p : Option NonNullPtr) (a : BitVec 64)
    (ha : a = nullablePtrAddr p) : decide (a = 0#64) = p.isNone := by
  cases p with
  | none => subst ha; rfl
  | some nn => subst ha; exact decide_eq_false nn.ne_zero

private abbrev ExprToTWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy t : HareTy}
    (e₁ : Expr Val Label FnSpec retTy t)
    (e₂ : Expr (HVar QVal) (HLabel Cont) HFn retTy t) : Prop :=
  ∀ {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    {k : HVar QVal t → QExpr QVal Cont rs}
    {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64},
    ListRel (DeferSim Γ Qret X) dsH dsT →
    (∀ v x m', VarRel t v x → Q v m' → LeanQbe.T.wp Γ Qret X (k x) m') →
    (∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m') →
    (∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m') →
    Expr.Wp dsH Q R A e₁ m →
    LeanQbe.T.wp Γ Qret X (compileExpr dsT k retK e₂) m

private abbrev ExprListToTWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy : HareTy} {ts : List HareTy}
    (es₁ : ExprList Val Label FnSpec retTy ts)
    (es₂ : ExprList (HVar QVal) (HLabel Cont) HFn retTy ts) : Prop :=
  ∀ {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    {Q : Tup Val ts → Mem 64 → Prop} {R : Post retTy} {A : AbortPost}
    {k : Tup (HVar QVal) ts → QExpr QVal Cont rs}
    {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64},
    ListRel (DeferSim Γ Qret X) dsH dsT →
    (∀ vs xs m', TRel VarRel vs xs → Q vs m' → LeanQbe.T.wp Γ Qret X (k xs) m') →
    (∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m') →
    (∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m') →
    ExprList.Wp dsH Q R A es₁ m →
    LeanQbe.T.wp Γ Qret X (compileExprList dsT k retK es₂) m

private abbrev ExprFieldsToTWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy : HareTy} {fs : StructFields}
    (es₁ : ExprFields Val Label FnSpec retTy fs)
    (es₂ : ExprFields (HVar QVal) (HLabel Cont) HFn retTy fs) : Prop :=
  ∀ {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    {Q : ValStruct fs → Mem 64 → Prop} {R : Post retTy} {A : AbortPost}
    {k : Tup (Arg QVal) (HareTy.toQbeTysFields fs) → QExpr QVal Cont rs}
    {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64},
    ListRel (DeferSim Γ Qret X) dsH dsT →
    (∀ vs xs m', ValRelStruct fs vs (vals xs) → Q vs m' → LeanQbe.T.wp Γ Qret X (k xs) m') →
    (∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m') →
    (∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m') →
    ExprFields.Wp dsH Q R A es₁ m →
    LeanQbe.T.wp Γ Qret X (compileExprFields dsT k retK es₂) m

private abbrev MatchArmsToTWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy resTy : HareTy} {ts : List HareTy}
    (as₁ : MatchArms Val Label FnSpec retTy resTy ts)
    (as₂ : MatchArms (HVar QVal) (HLabel Cont) HFn retTy resTy ts) : Prop :=
  ∀ {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    {Q : Post resTy} {R : Post retTy} {A : AbortPost}
    {v : ValTagged ts} {xv : Tup (Arg QVal) (HareTy.toQbeTysTagged ts)}
    {k : HVar QVal resTy → QExpr QVal Cont rs}
    {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64},
    ListRel (DeferSim Γ Qret X) dsH dsT →
    ValRelTagged ts v (vals xv) →
    (∀ r xr m', VarRel resTy r xr → Q r m' → LeanQbe.T.wp Γ Qret X (k xr) m') →
    (∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m') →
    (∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m') →
    MatchArms.Wp dsH Q R A v as₁ m →
    LeanQbe.T.wp Γ Qret X (compileMatchArms dsT k retK xv as₂) m

private abbrev SwitchCasesToTWpProp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy scrutTy resTy : HareTy}
    (cs₁ : SwitchCases Val Label FnSpec retTy scrutTy resTy)
    (cs₂ : SwitchCases (HVar QVal) (HLabel Cont) HFn retTy scrutTy resTy) : Prop :=
  ∀ {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    {Q : Post resTy} {R : Post retTy} {A : AbortPost}
    {v : Val scrutTy} {xv : HVar QVal scrutTy}
    {k : HVar QVal resTy → QExpr QVal Cont rs}
    {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64},
    ListRel (DeferSim Γ Qret X) dsH dsT →
    VarRel scrutTy v xv →
    (∀ r xr m', VarRel resTy r xr → Q r m' → LeanQbe.T.wp Γ Qret X (k xr) m') →
    (∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m') →
    (∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m') →
    SwitchCases.Wp dsH Q R A v cs₁ m →
    LeanQbe.T.wp Γ Qret X (compileSwitchCases dsT k retK xv cs₂) m

private theorem compileSubslice_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy elemTy : HareTy}
    {eS₁ : Expr Val Label FnSpec retTy (.slice elemTy)}
    {eS₂ : Expr (HVar QVal) (HLabel Cont) HFn retTy (.slice elemTy)}
    {eLo₁ eHi₁ : Expr Val Label FnSpec retTy .size}
    {eLo₂ eHi₂ : Expr (HVar QVal) (HLabel Cont) HFn retTy .size}
    (ihs : @ExprToTWpProp Γ rs Qret X retTy (.slice elemTy) eS₁ eS₂)
    (ihlo : @ExprToTWpProp Γ rs Qret X retTy .size eLo₁ eLo₂)
    (ihhi : @ExprToTWpProp Γ rs Qret X retTy .size eHi₁ eHi₂) :
    @ExprToTWpProp Γ rs Qret X retTy (.slice elemTy)
      (.subslice eS₁ eLo₁ eHi₁) (.subslice eS₂ eLo₂ eHi₂) :=
  fun hds hk hret hA hw =>
    ihs hds (fun s (xd, xl, xc, ()) _ ⟨hdEq, hlEq, hcEq⟩ hw1 =>
      ihlo hds (fun lo (xlo, ()) _ hxlo hw2 =>
        ihhi hds (fun hi (xhi, ()) m₃ hxhi hw3 => by
          have hloEq : xlo.val = lo := hxlo
          have hhiEq : xhi.val = hi := hxhi
          refine wp_jnz_and_ule xlo xhi xl _ _ (fun hbd' => ?_) (fun hnbd' => ?_)
          · have hbd : lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat := by
              rwa [hloEq, hhiEq, show xl.val = s.len from hlEq] at hbd'
            rw [ite_eq_left hbd] at hw3
            let resArg : HVar QVal (.slice elemTy) :=
              (.var (xd.val + xlo.val * BitVec.ofNat 64 elemTy.stride),
               .var (xhi.val - xlo.val), .var (xc.val - xlo.val), ())
            cases hdata : s.data with
            | none =>
                rw [hdata] at hw3
                rcases hw3 with ⟨rfl, rfl, hq⟩
                exact hk ⟨none, 0#64, s.cap⟩ resArg m₃
                  ⟨by show xd.val + xlo.val * BitVec.ofNat 64 elemTy.stride = 0#64
                      rw [show xd.val = s.dataAddr from hdEq, SliceVal.dataAddr, hdata,
                        nullablePtrAddr, hloEq, BitVec.zero_mul, BitVec.add_zero],
                   by show xhi.val - xlo.val = 0#64; rw [hhiEq, hloEq]; rfl,
                   by show xc.val - xlo.val = s.cap
                      rw [show xc.val = s.cap from hcEq, hloEq, BitVec.sub_zero]⟩ hq
            | some p =>
                rw [hdata] at hw3
                exact hk
                  ⟨nullablePtrOfAddr (p.addr + BitVec.ofNat 64 (lo.toNat * elemTy.stride)),
                    hi - lo, s.cap - lo⟩ resArg m₃
                  ⟨by show xd.val + xlo.val * BitVec.ofNat 64 elemTy.stride =
                        nullablePtrAddr (nullablePtrOfAddr
                          (p.addr + BitVec.ofNat 64 (lo.toNat * elemTy.stride)))
                      rw [show xd.val = s.dataAddr from hdEq, SliceVal.dataAddr, hdata,
                        nullablePtrAddr, hloEq, mul_stride_eq, nullablePtrAddr_ofAddr],
                   by show xhi.val - xlo.val = hi - lo; rw [hhiEq, hloEq],
                   by show xc.val - xlo.val = s.cap - lo
                      rw [show xc.val = s.cap from hcEq, hloEq]⟩ hw3
          · have hnbd : ¬ (lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ s.len.toNat) := by
              rwa [hloEq, hhiEq, show xl.val = s.len from hlEq] at hnbd'
            rw [ite_eq_right hnbd] at hw3
            exact hA .sliceOob m₃ hw3) hret hA hw2) hret hA hw1) hret hA hw

private theorem compileMatchArmsCons_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy resTy hd : HareTy} {tl : List HareTy}
    {a₁ : Val hd → Expr Val Label FnSpec retTy resTy}
    {a₂ : HVar QVal hd → Expr (HVar QVal) (HLabel Cont) HFn retTy resTy}
    {r₁ : MatchArms Val Label FnSpec retTy resTy tl}
    {r₂ : MatchArms (HVar QVal) (HLabel Cont) HFn retTy resTy tl}
    (iha : ∀ x₁ x₂, VarRel hd x₁ x₂ → @ExprToTWpProp Γ rs Qret X retTy resTy (a₁ x₁) (a₂ x₂))
    (ihr : @MatchArmsToTWpProp Γ rs Qret X retTy resTy tl r₁ r₂) :
    @MatchArmsToTWpProp Γ rs Qret X retTy resTy (hd :: tl) (.cons a₁ r₁) (.cons a₂ r₂) :=
  fun {dsH dsT Q R A v xv k retK m} hds hxv hk hret hA hw => by
    cases tl with
    | nil =>
        cases r₁ with | nil => cases r₂ with | nil =>
          cases v with
          | inl x => exact iha x xv hxv hds hk hret hA hw
          | inr e => exact nomatch e
    | cons u ms =>
        rcases xv with ⟨_, rest⟩
        cases v with
        | inl x =>
            have hxv' : _ ∧ ValRel hd x (tupSplit (as := hd.toQbeTys)
                (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).1 := hxv
            rw [vals_tupSplit (as := hd.toQbeTys)
              (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hxv'
            exact ⟨fun _ => iha x _ hxv'.2 hds hk hret hA hw,
              fun hf => (by rw [hxv'.1] at hf; cases hf)⟩
        | inr r =>
            have hxv' : _ ∧ ValRelTagged (u :: ms) r (tupSplit (as := hd.toQbeTys)
                (bs := HareTy.toQbeTysTagged (u :: ms)) (vals rest)).2 := hxv
            rw [vals_tupSplit (as := hd.toQbeTys)
              (bs := HareTy.toQbeTysTagged (u :: ms)) rest] at hxv'
            exact ⟨fun ht => (by rw [hxv'.1] at ht; cases ht),
              fun _ => ihr hds hxv'.2 hk hret hA hw⟩

/-- **Main Expression Compiler Correctness Theorem (`Expr.Sim.toT_wp`).** -/
public theorem Expr.Sim.toT_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy t : HareTy}
    {e₁ : Expr Val Label FnSpec retTy t}
    {e₂ : Expr (HVar QVal) (HLabel Cont) HFn retTy t}
    (hsim : Expr.Sim VarRel LabelSim (FnOk Γ) e₁ e₂) :
    ∀ {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
      {Q : Post t} {R : Post retTy} {A : AbortPost}
      {k : HVar QVal t → QExpr QVal Cont rs}
      {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64},
      ListRel (DeferSim Γ Qret X) dsH dsT →
      (∀ v x m', VarRel t v x → Q v m' → LeanQbe.T.wp Γ Qret X (k x) m') →
      (∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m') →
      (∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m') →
      Expr.Wp dsH Q R A e₁ m →
      LeanQbe.T.wp Γ Qret X (compileExpr dsT k retK e₂) m :=
  (sim_rec_bundle (RV := VarRel) (RL := LabelSim) (RF := FnOk Γ)
    (m1 := @ExprToTWpProp Γ rs Qret X) (m2 := @ExprListToTWpProp Γ rs Qret X)
    (m3 := @ExprFieldsToTWpProp Γ rs Qret X) (m4 := @MatchArmsToTWpProp Γ rs Qret X)
    (m5 := @SwitchCasesToTWpProp Γ rs Qret X)
    (fun hx => fun _ hk _ _ hw => hk _ _ _ hx hw)
    (fun {retTy t} v => fun _ hk _ _ hw => hk v _ _ (valRel_constArgs t v) hw)
    (fun op ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ _ _ hx hop =>
        emitUnOp_wp op hx (UnOp.wp_mono (fun _ hr _ hy => hk _ _ _ hy hr) hop)) hret hA hw)
    (fun op ih1 ih2 => fun hds hk hret hA hw =>
      ih1 hds (fun _ _ _ hx h2w =>
        ih2 hds (fun _ _ _ hy hop =>
          emitBinOp_wp op hx hy (BinOp.wp_mono (fun _ hr _ hz => hk _ _ _ hz hr) hop))
          hret hA h2w) hret hA hw)
    (fun op ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ _ _ hx hop =>
        emitCastOp_wp op hx
          (CastOp.wp_mono (fun _ hr _ hy => hk _ _ _ hy hr) (fun _ ha => hA _ _ ha) hop))
        hret hA hw)
    (fun idx ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ _ _ hx hq => emitIsType_wp idx hx fun b hb => hk _ (b, ()) _ hb hq)
        hret hA hw)
    (fun ihe => fun hds hk hret hA hw =>
      ihe hds (fun p (a, ()) _ hx hq => hk p.isNone _ _ (isNull_decide_eq p a.val hx) hq)
        hret hA hw)
    (fun ihes => fun hds hk hret hA hw =>
      ihes hds (fun _ _ _ hvs hq => hk _ _ _ (valRelList_tup_ofTup (valRelList_of_trel hvs)) hq)
        hret hA hw)
    (fun idx ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ _ _ hx hq => hk _ _ _ (valRel_projTupleArgs idx hx) hq) hret hA hw)
    (fun _ _ ihes => fun hds hk hret hA hw => ihes hds hk hret hA hw)
    (fun idx ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ _ _ hx hq => hk _ _ _ (valRel_projStructArgs idx hx) hq) hret hA hw)
    (fun ihd ihl ihc => fun hds hk hret hA hw =>
      ihd hds (fun d (_, ()) _ hxd hw1 =>
        ihl hds (fun l (_, ()) _ hxl hw2 =>
          ihc hds (fun c (_, ()) _ hxc hw3 =>
            hk ⟨d, l, c⟩ _ _ ⟨hxd, hxl, hxc⟩ hw3) hret hA hw2) hret hA hw1) hret hA hw)
    (fun ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ (_, _, _, ()) _ hx hq => hk _ _ _ hx.2.1 hq) hret hA hw)
    (fun ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ (_, _, _, ()) _ hx hq => hk _ _ _ hx.2.2 hq) hret hA hw)
    (fun ihe => fun hds hk hret hA hw =>
      ihe hds (fun _ (_, _, _, ()) _ hx hq => hk _ _ _ (show _ = _ from hx.1) hq) hret hA hw)
    (fun {retTy elemTy} _ _ ihp => fun hds hk hret hA hw =>
      ihp hds (fun p (a, ()) _ hx ⟨v, hload, hq⟩ =>
        emitLoadHare_wp elemTy a ((show a.val = p.addr from hx).symm ▸ hload)
          (fun x hr => hk v x _ hr hq)) hret hA hw)
    (fun {retTy elemTy} _ _ _ _ ihp ihv => fun hds hk hret hA hw =>
      ihp hds (fun p (a, ()) _ hxp hw1 =>
        ihv hds (fun v xv _ hxv ⟨hok, hq⟩ =>
          have ha : a.val = p.addr := hxp
          emitStoreHare_wp elemTy a hxv (ha.symm ▸ hok)
            (ha.symm ▸ hk () () _ trivial hq)) hret hA hw1) hret hA hw)
    (fun {retTy elemTy} _ _ _ _ ihs ihi => fun hds hk hret hA hw =>
      ihs hds (fun s (xd, xl, _, ()) _ hxs hw1 =>
        ihi hds (fun idx (xi, ()) m₂ hxi hw2 => by
          have hidx : xi.val = idx := hxi
          have hlen : xl.val = s.len := hxs.2.1
          have hdat : xd.val = s.dataAddr := hxs.1
          refine wp_cmp_ult_jnz xi xl _ _ (fun hlt' => ?_) (fun hnlt' => ?_)
          · have hlt : idx.toNat < s.len.toNat := by rwa [hidx, hlen] at hlt'
            rw [ite_eq_left hlt] at hw2
            obtain ⟨p, v, hp, hload, hq⟩ := hw2
            have haddr : xd.val + xi.val * BitVec.ofNat 64 elemTy.stride =
                p.addr + BitVec.ofNat 64 (idx.toNat * elemTy.stride) := by
              rw [hdat, SliceVal.dataAddr, hp, nullablePtrAddr, hidx, mul_stride_eq]
            exact emitLoadHare_wp elemTy
              (.var (xd.val + xi.val * BitVec.ofNat 64 elemTy.stride))
              (haddr.symm ▸ hload) (fun x hx => hk v x m₂ hx hq)
          · have hnotlt : ¬ idx.toNat < s.len.toNat := by rwa [hidx, hlen] at hnlt'
            rw [ite_eq_right hnotlt] at hw2
            exact hA .indexOob m₂ hw2) hret hA hw1) hret hA hw)
    (fun {retTy elemTy} _ _ _ _ _ _ ihs ihi ihv => fun hds hk hret hA hw =>
      ihs hds (fun s (xd, xl, _, ()) _ hxs hw1 =>
        ihi hds (fun idx (xi, ()) m₂ hxi hw2 => by
          have hidx : xi.val = idx := hxi
          have hlen : xl.val = s.len := hxs.2.1
          have hdat : xd.val = s.dataAddr := hxs.1
          refine wp_cmp_ult_jnz xi xl _ _ (fun hlt' => ?_) (fun hnlt' => ?_)
          · have hlt : idx.toNat < s.len.toNat := by rwa [hidx, hlen] at hlt'
            rw [ite_eq_left hlt] at hw2
            exact ihv hds (fun v xv _ hxv ⟨p, hp, hok, hq⟩ => by
              have haddr : xd.val + xi.val * BitVec.ofNat 64 elemTy.stride =
                  p.addr + BitVec.ofNat 64 (idx.toNat * elemTy.stride) := by
                rw [hdat, SliceVal.dataAddr, hp, nullablePtrAddr, hidx, mul_stride_eq]
              exact emitStoreHare_wp elemTy
                (.var (xd.val + xi.val * BitVec.ofNat 64 elemTy.stride))
                hxv (haddr.symm ▸ hok) (haddr.symm ▸ hk () () _ trivial hq)) hret hA hw2
          · have hnotlt : ¬ idx.toNat < s.len.toNat := by rwa [hidx, hlen] at hnlt'
            rw [ite_eq_right hnotlt] at hw2
            exact hA .indexOob m₂ hw2) hret hA hw1) hret hA hw)
    (fun ihs ihlo ihhi => compileSubslice_wp ihs ihlo ihhi)
    (fun ihe ihb => fun hds hk hret hA hw =>
      ihe hds (fun v x _ hx hbw => ihb v x hx hds hk hret hA hbw) hret hA hw)
    (fun ihc iht ihe => fun hds hk hret hA hw =>
      withJoin_wp fun _ hj =>
        ihc hds (fun b (xb, ()) _ hxb ⟨h1, h2⟩ =>
          have hb : xb.val = b := hxb
          ⟨fun ht' => iht hds (joinCont_wp hk hj) hret hA (h1 (hb.symm.trans ht')),
           fun hf' => ihe hds (joinCont_wp hk hj) hret hA (h2 (hb.symm.trans hf'))⟩)
          hret hA hw)
    (fun ihs ihcs => fun hds hk hret hA hw =>
      withJoin_wp fun _ hj =>
        ihs hds (fun _ _ _ hxv hcw => ihcs hds hxv (joinCont_wp hk hj) hret hA hcw) hret hA hw)
    (fun ihs ihas => fun hds hk hret hA hw =>
      withJoin_wp fun _ hj =>
        ihs hds (fun _ _ _ hxv hmw => ihas hds hxv (joinCont_wp hk hj) hret hA hmw) hret hA hw)
    (fun ihs ihn ihp => fun hds hk hret hA hw => by
      rw [wp_matchNull_eq] at hw
      refine withJoin_wp fun _ hj => ihs hds ?_ hret hA hw
      intro p ⟨a, ⟨⟩⟩ _ hxp hmw
      have ha : a.val = nullablePtrAddr p := hxp
      cases p with
      | none =>
          dsimp only [nullablePtrAddr] at ha
          exact wp_cmp_eq_jnz a (.imm 0#64) _ _
            (fun _ => ihn hds (joinCont_wp hk hj) hret hA hmw) (fun hne => _root_.absurd ha hne)
      | some nn =>
          dsimp only [nullablePtrAddr] at ha
          exact wp_cmp_eq_jnz a (.imm 0#64) _ _
            (fun heq => _root_.absurd (ha.symm.trans heq) nn.ne_zero)
            (fun _ => ihp nn (a, ()) ha hds (joinCont_wp hk hj) hret hA hmw))
    (fun ihb => fun hds hk hret hA hw =>
      fun (jBlk, ()) ⟨hclosed, _⟩ =>
        ihb (_, _) ⟨_, jBlk⟩
          ⟨hds.length_eq, fun v xs m' hr hq =>
            hclosed xs m' (hk v (tupVarsToArgs xs) m' (varRel_tupVarsToArgs hr) hq)⟩
          hds (joinCont_wp hk hclosed) hret hA hw)
    (fun {retTy st t} _ _ _ _ ihi ihb => fun hds hk hret hA hw =>
      ihi hds (fun s0 xs0 m0 hxs0 hinv =>
        fun (jCont, jBrk, ()) ⟨hcCont, hcBrk, _⟩ =>
          let Inv : Post st := fun s m' => ∀ xs, ValRel st s xs → jCont xs m'
          have hbrkSim : LabelSim t (_, _) ⟨_, jBrk⟩ :=
            ⟨hds.length_eq, fun v ys m' hr hq =>
              hcBrk ys m' (hk v (tupVarsToArgs ys) m' (varRel_tupVarsToArgs hr) hq)⟩
          have hcontSim : LabelSim st (_, Inv) ⟨_, jCont⟩ :=
            ⟨hds.length_eq, fun _ xs _ hr hi' => hi' xs hr⟩
          hinv Inv
            (fun s m' hbw xs hr =>
              hcCont xs m'
                (ihb (_, Inv) ⟨_, jCont⟩ (_, _) ⟨_, jBrk⟩ s (tupVarsToArgs xs)
                    hcontSim hbrkSim (varRel_tupVarsToArgs hr)
                  hds (fun _ xs' _ hr' hi' => hi' (vals xs') hr') hret hA hbw))
            (vals xs0) hxs0) hret hA hw)
    (fun hl ihe => fun hds _ hret hA hw =>
      ihe hds (fun v xv _ hxv hunw => by
        rw [← hds.length_eq, ← hl.1]
        exact unwindT_wp hds (next := .jump _ xv) (fun m'' hq => hl.2 v (vals xv) m'' hxv hq) hunw)
        hret hA hw)
    (fun ihe => fun hds _ hret hA hw =>
      ihe hds (fun rv xrv _ hxrv hunw => by
        rw [← hds.length_eq]
        exact unwindT_wp hds (fun m'' hr => hret rv xrv m'' hxrv hr) hunw) hret hA hw)
    (fun r => fun _ _ _ hA hw => hA r _ hw)
    (fun ihe => fun hds _ hret hA hw => ihe hds (fun v _ _ _ => nomatch v) hret hA hw)
    (fun {_ _ c₁ c₂ _ _} ihc ihb => fun {_ _ _ _ A k _ _} hds hk hret hA hw =>
      let dSim : DeferSim Γ Qret X
          (fun K m' => Expr.Wp [] (fun _ m'' => K m'') neverPost A c₁ m')
          (fun next => withJoinUnit next fun jAfter =>
            compileExpr [] (fun _ => jAfter) (fun _ => .hlt) c₂) :=
        fun _ next hnext _ hcw =>
          withJoinUnit_wp fun _ hj =>
            ihc .nil (fun _ _ m'' _ hK => hj m'' (hnext m'' hK)) (fun rv => nomatch rv) hA hcw
      ihb (.cons dSim hds)
        (fun v xv _ hxv hd => dSim _ _ (fun m'' hq => hk v xv m'' hxv hq) _ hd) hret hA hw)
    (fun {retTy as r} _ _ _ _ hf ihes => fun hds hk hret hA hw =>
      ihes hds (fun argVals argTup _ hargs hunw =>
        unwindIfNeverT_wp r hds
          (fun m₁ ⟨P, E, hcall, hP, hE⟩ =>
            ⟨fun rv m'' => ∃ v, ValRel r v rv ∧ P v m'', abortToXPost E,
             hf argVals (vals (joinArgTup argTup)) m₁ P E (valRelList_of_trel hargs) hcall,
             fun rv m'' ⟨v, hrv, hp⟩ =>
               hk v (tupVarsToArgs rv) m'' (varRel_tupVarsToArgs hrv) (hP v m'' hp),
             fun _ _ _ _ hx => abortToXPost_elim (fun a m'' he => hA a m'' (hE a m'' he)) hx⟩)
          hunw) hret hA hw)
    (fun _ hk _ _ hw => hk () () _ .nil hw)
    (fun ihh iht => fun hds hk hret hA hw =>
      ihh hds (fun v x _ hx htw =>
        iht hds (fun vs xs m' hxs hq => hk (v, vs) (x, xs) m' (.cons hx hxs) hq)
          hret hA htw) hret hA hw)
    (fun _ hk _ _ hw => hk () () _ trivial hw)
    (fun {retTy nm hd tl} _ _ _ _ ihh iht => fun hds hk hret hA hw =>
      ihh hds (fun v x _ hx htw =>
        iht hds (fun vs xs m' hxs hq => hk (v, vs) (tupAppend x xs) m' (by
          dsimp only [ValRelStruct, HareTy.toQbeTysFields]
          rw [vals_tupAppend (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) x xs,
            tupSplit_tupAppend]
          exact ⟨hx, hxs⟩) hq) hret hA htw) hret hA hw)
    (fun {_ _ _ _ _ v _ _ _ _} _ _ _ _ _ _ => nomatch v)
    (fun iha ihr => compileMatchArmsCons_wp iha ihr)
    (fun ihb => fun hds _ hk hret hA hw => ihb hds hk hret hA hw)
    (fun {retTy scrutTy resTy} _ _ _ _ pat ihb ihr => fun hds hxv hk hret hA hw =>
      withJoinBool2_wp fun _ _ hjEq hjNe =>
        emitEqBranch_wp scrutTy pat hxv
          (fun heq => by
            letI : DecidableEq (Val scrutTy) := Val.decEq scrutTy
            dsimp only [SwitchCases.Wp] at hw; rw [ite_eq_left heq] at hw
            exact hjEq _ (ihb hds hk hret hA hw))
          (fun hne => by
            letI : DecidableEq (Val scrutTy) := Val.decEq scrutTy
            dsimp only [SwitchCases.Wp] at hw; rw [ite_eq_right hne] at hw
            exact hjNe _ (ihr hds hxv hk hret hA hw)))).1 hsim

/-- Public alias for `Expr.Sim.toT_wp`. -/
public theorem Expr.toT_wp {Γ : Env} {rs : List Ty} {Qret : QPost rs} {X : XPost}
    {retTy t : HareTy}
    {e₁ : Expr Val Label FnSpec retTy t} {e₂ : Expr (HVar QVal) (HLabel Cont) HFn retTy t}
    (hsim : Expr.Sim VarRel LabelSim (FnOk Γ) e₁ e₂)
    {dsH : List DeferWp} {dsT : List (QExpr QVal Cont rs → QExpr QVal Cont rs)}
    {Q : Post t} {R : Post retTy} {A : AbortPost}
    {k : HVar QVal t → QExpr QVal Cont rs}
    {retK : HVar QVal retTy → QExpr QVal Cont rs} {m : Mem 64}
    (hds : ListRel (DeferSim Γ Qret X) dsH dsT)
    (hk : ∀ v x m', VarRel t v x → Q v m' → LeanQbe.T.wp Γ Qret X (k x) m')
    (hret : ∀ rv x m', VarRel retTy rv x → R rv m' → LeanQbe.T.wp Γ Qret X (retK x) m')
    (hA : ∀ a m', A a m' → X hareAbortSym [qi32] (a.code, ()) m')
    (hw : Expr.Wp dsH Q R A e₁ m) :
    LeanQbe.T.wp Γ Qret X (compileExpr dsT k retK e₂) m :=
  hsim.toT_wp hds hk hret hA hw

/-! ## 2. Function & Acyclic Module Correctness (`ClosedModule.toT_ok`) -/

/-- **Function Compiler Correctness (`Func.toT_wp`).** -/
public theorem Func.toT_wp {Γ : Env} {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf)
    {args : Tup Val as} {xs : Tup QVal (HareTy.toQbeTysList as)} {m : Mem 64}
    {P : Post r} {E : AbortPost} {Q : QPost r.toQbeTys} {X : XPost}
    (hrel : ValRelList as args xs) (hw : f.wp args m P E)
    (hQ : ∀ v rv m', ValRel r v rv → P v m' → Q rv m')
    (hX : ∀ a m', E a m' → X hareAbortSym [qi32] (a.code, ()) m') :
    LeanQbe.T.Func.wp Γ f.toFunc xs m Q X :=
  have hxs : TRel VarRel args (splitArgTup as (tupVarsToArgs xs)) :=
    trel_splitArgTup_of_valRelList (by rwa [vals_tupVarsToArgs])
  (hwf.toSim VarRel LabelSim (FnOk Γ) hxs).toT_wp .nil
    (fun v x m' hr hp => hQ v (vals x) m' hr hp)
    (fun v x m' hr hp => hQ v (vals x) m' hr hp) hX hw

private theorem func_toModule_ok_priv {as : List HareTy} {r : HareTy} (name : Sym) {f : Func as r}
    (hwf : f.Wf) {S : FnSpec as r} (hspec : ∀ args m P E, S args m P E → f.wp args m P E) :
    ModuleOk (fnEnv name S) (f.toModule name) := by
  refine ⟨List.Pairwise.cons (fun _ h => nomatch h) .nil, fun pre fn post hsplit => ?_⟩
  cases pre with
  | cons _ tl => cases tl <;> cases hsplit
  | nil =>
      cases hsplit
      refine ⟨f.toFn_wf name hwf, f.toFn_callsOk name hwf, fun xs m Q X hΓ => ?_⟩
      obtain ⟨S', hmem, _, has, hbs, args, P, E, hrel, hS, hP, hE⟩ := hΓ
      cases List.mem_singleton.mp hmem
      cases has; cases hbs
      exact Func.toT_wp hwf hrel (hspec args m P E hS) hP hE

/-- **Single-Function Module Correctness (`Func.toModule_ok`).** -/
public theorem Func.toModule_ok {as : List HareTy} {r : HareTy} (name : Sym) {f : Func as r}
    (hwf : f.Wf) {S : FnSpec as r} (hspec : ∀ args m P E, S args m P E → f.wp args m P E) :
    ModuleOk (fnEnv name S) (f.toModule name) :=
  func_toModule_ok_priv name hwf hspec

private theorem module_wp_exists_with {exports : List FnSig}
    {m₁ : Module Val Label FnSpec exports}
    {m₂ : Module (fun _ => Unit) (fun _ => Unit) HFn exports}
    (hsim : Module.Sim (L₁ := Label) (L₂ := fun _ => Unit)
      (fun _ _ _ => True) (fun _ _ _ _ => True) m₁ m₂) :
    ∀ (seen : List Sym) {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports},
      Module.Wp m₁ specs → ∃ Fs, Module.WpWith Fs seen m₁ specs := by
  induction hsim with
  | letFn name _ _ ihk =>
      intro seen _ ⟨F, hF, hrest⟩
      let sym := freshSym seen name
      obtain ⟨Fs, hFs⟩ := ihk F sym trivial (sym :: seen) hrest
      exact ⟨⟨sym, _, _, F⟩ :: Fs, F, rfl, hF, hFs⟩
  | letMutRec _ _ _ => intro _ _ hw; exact hw.elim
  | export_ _ => intro _ _ hw; exact ⟨[], hw⟩

private theorem module_wpWith_acyclic {exports : List FnSig}
    {m₁ : Module Val Label FnSpec exports}
    {m₂ : Module (fun _ => Unit) (fun _ => Unit) HFn exports}
    (hsim : Module.Sim (L₁ := Label) (L₂ := fun _ => Unit)
      (fun _ _ _ => True) (fun _ _ _ _ => True) m₁ m₂) :
    ∀ (Fs : List AnyHareSpec) (seen : List Sym)
      {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports},
      Module.WpWith Fs seen m₁ specs → m₂.IsAcyclic := by
  induction hsim with
  | letFn _ _ _ ihk =>
      intro Fs _ _ hw
      cases Fs with
      | nil => exact hw.elim
      | cons _ Fs' =>
          obtain ⟨F, _, _, hw'⟩ := hw
          exact fun f => ihk F f trivial Fs' _ hw'
  | letMutRec _ _ _ => intro Fs _ _ hw; cases Fs <;> exact hw.elim
  | export_ _ => intro _ _ _ _; exact trivial

private theorem envOfSpecs_fnOk {Fs : List AnyHareSpec} {S : AnyHareSpec} (hmem : S ∈ Fs) :
    FnOk (envOfSpecs Fs) S.as S.r S.spec S.sym :=
  fun args _ _ P E hrel hS =>
    ⟨S, hmem, rfl, rfl, rfl, args, P, E, hrel, hS,
      fun v _ _ hr hp => ⟨v, hr, hp⟩, fun a _ he => ⟨a, rfl, rfl, he⟩⟩

private theorem module_toT_walk {exports : List FnSig} {FsAll : List AnyHareSpec}
    {m₁ : Module Val Label FnSpec exports} {m₂ : Module (HVar QVal) (HLabel Cont) HFn exports}
    (hsim : Module.Sim VarRel (FnOk (envOfSpecs FsAll)) m₁ m₂) :
    ∀ {m₀ : Module (fun _ => Unit) (fun _ => Unit) HFn exports},
      Module.Sim (L₁ := fun _ => Unit) (L₂ := HLabel Cont)
        (fun _ _ _ => True) (fun _ _ f₁ f₂ => f₁ = f₂) m₀ m₂ →
      ∀ (j : Nat) (seen : List Sym) (Fs : List AnyHareSpec)
        {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports},
        (∀ S ∈ Fs, S ∈ FsAll) →
        Module.WpWith Fs seen m₁ specs →
        Module.fnSigs seen m₀ = Fs.map (fun S => (S.sym, S.as, S.r)) ∧
        (∀ (k : Nat) (S : AnyHareSpec), Fs[k]? = some S →
          ∀ (xs : Tup QVal (HareTy.toQbeTysList S.as)) (m : Mem 64)
            (Q : QPost S.r.toQbeTys) (X : XPost),
            fnSpecToT S.spec xs m Q X →
            LeanQbe.T.wp (envOfSpecs FsAll) Q X (Module.fnBody S.as S.r xs (j + k) j seen m₂) m) ∧
        TRel (fun sig spec sym => FnOk (envOfSpecs FsAll) sig.1 sig.2 spec sym)
          specs (Module.exportSyms seen m₀) := by
  induction hsim with
  | letFn name hb _ ihk =>
      intro _ hsim0 j seen Fs _ hsub hw
      cases hsim0 with
      | letFn _ _ hk0 =>
          cases Fs with
          | nil => exact hw.elim
          | cons S Fs' =>
              obtain ⟨F, rfl, hF, hw'⟩ := hw
              let sym := freshSym seen name
              obtain ⟨hsigs, hbodies, hexps⟩ :=
                ihk F sym (envOfSpecs_fnOk (hsub _ (.head _))) (hk0 sym sym rfl)
                  (j + 1) (sym :: seen) Fs' (fun S' hS' => hsub S' (.tail _ hS')) hw'
              refine ⟨congrArg ((sym, _, _) :: ·) hsigs, ?_, hexps⟩
              intro k S' hget xs m Q X hspec
              cases k with
              | zero =>
                  cases hget
                  obtain ⟨args, P, E, hrel, hS, hP, hE⟩ := hspec
                  rw [Nat.add_zero]; dsimp only [Module.fnBody]
                  simp only [↓reduceIte, and_self, ↓reduceDIte]
                  have hxs : TRel VarRel args (splitArgTup _ (tupVarsToArgs xs)) :=
                    trel_splitArgTup_of_valRelList (by rwa [vals_tupVarsToArgs])
                  exact (hb LabelSim args _ hxs).toT_wp .nil
                    (fun v xv m' hr hp => hP v (vals xv) m' hr hp)
                    (fun v xv m' hr hp => hP v (vals xv) m' hr hp) hE (hF args m P E hS)
              | succ k =>
                  have hne : j ≠ j + 1 + k := by omega
                  have hadd : j + (k + 1) = j + 1 + k := by omega
                  dsimp only [Module.fnBody]; simp only [hadd, hne, ↓reduceIte]
                  exact hbodies k S' hget xs m Q X hspec
  | letMutRec _ _ _ => intro _ _ _ _ Fs _ _ hw; cases Fs <;> exact hw.elim
  | export_ hfs =>
      intro _ hsim0 _ _ Fs _ _ hw
      cases hsim0 with
      | export_ hfs0 =>
          cases Fs with
          | cons => exact hw.elim
          | nil =>
              rw [trel_eq_of_eq hfs0]
              exact ⟨rfl, fun _ _ h => by simp at h,
                trel_trans (fun hab hf args xs m P E hrel hS =>
                  hf args xs m P E hrel (hab args m P E hS)) hw hfs⟩

public theorem mem_unique_of_nodup_map {α β : Type} (key : α → β) {xs : List α}
    (hnd : (xs.map key).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (heq : key a = key b) : a = b := by
  induction xs with
  | nil => nomatch ha
  | cons x rest ih =>
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (heq ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hnd.1
      · exact absurd (heq.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hnd.1
      · exact ih hnd.2 ha' hb'

public theorem toT_names_eq_map_sym {α : Type} {exports : List FnSig} {M : ClosedModule exports}
    (Fs : List α) (sym : α → Sym) (as : α → List HareTy) (r : α → HareTy)
    (hsigs : Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn) =
      Fs.map (fun S => (sym S, as S, r S))) :
    M.toT.names = Fs.map sym := by
  unfold LeanQbe.T.Module.names ClosedModule.toT
  simp only [List.map_nil, List.append_nil, List.map_map, Function.comp_def, hsigs]
  have go : ∀ (k : Nat) (xs : List α),
      ((xs.map (fun S => (sym S, as S, r S))).zipIdx k).map (fun x => x.1.1) = xs.map sym := by
    intro k xs
    induction xs generalizing k with
    | nil => rfl
    | cons hd tl ih => exact congrArg (sym hd :: ·) (ih (k + 1))
  exact go 0 Fs

/-- **End-to-End Compiler Correctness with Explicit Spec List (`ClosedModule.toT_ok_with`).** -/
public theorem ClosedModule.toT_ok_with {exports : List FnSig} (M : ClosedModule exports)
    (Fs : List AnyHareSpec) {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports}
    (hwf : M.Wf) (hw : Module.WpWith Fs [hareAbortSym] (M Val Label FnSpec) specs) :
    ModuleOk (envOfSpecs Fs) M.toT ∧
      TRel (fun sig spec sym => FnOk (envOfSpecs Fs) sig.1 sig.2 spec sym) specs M.exportSyms := by
  obtain ⟨hsigs, hbodies, hexps⟩ :=
    module_toT_walk (FsAll := Fs) (hwf.toSim VarRel (FnOk (envOfSpecs Fs)))
      (hwf.toSim (fun _ _ _ => True) (fun _ _ f₁ f₂ => f₁ = f₂))
      0 [hareAbortSym] Fs (fun _ h => h) hw
  have hndSyms : (Fs.map AnyHareSpec.sym).Nodup := by
    have hnd := M.toT_namesNodup
    rwa [LeanQbe.T.Module.namesNodup,
      toT_names_eq_map_sym Fs AnyHareSpec.sym AnyHareSpec.as AnyHareSpec.r hsigs] at hnd
  have hacyc : (M (fun _ => Unit) (fun _ => Unit) HFn).IsAcyclic :=
    module_wpWith_acyclic (hwf.toSim (fun _ _ _ => True) (fun _ _ _ _ => True)) Fs
      [hareAbortSym] hw
  refine ⟨⟨M.toT_namesNodup, fun pre fn post hsplit => ?_⟩, hexps⟩
  have hmemFn : fn ∈ M.toT.fns := hsplit ▸ List.mem_append_right pre (.head _)
  refine ⟨M.toT_fns_wf hwf fn hmemFn, M.toT_callsOk hwf hacyc pre fn post hsplit, ?_⟩
  simp only [ClosedModule.toT, List.mem_map] at hmemFn
  obtain ⟨⟨⟨_, _, _⟩, i⟩, hmemZip, rfl⟩ := hmemFn
  have hi := List.mem_zipIdx_iff_getElem?.mp hmemZip
  rw [hsigs, List.getElem?_map] at hi
  obtain ⟨⟨sym', as', r', spec'⟩, hS, hSeq⟩ := Option.map_eq_some_iff.mp hi
  simp only [Prod.mk.injEq] at hSeq
  rcases hSeq with ⟨rfl, rfl, rfl⟩
  intro xs m Q X ⟨S', hS'mem, hsymEq, has, hbs, hspec⟩
  have hEqS : S' = ⟨sym', as', r', spec'⟩ :=
    mem_unique_of_nodup_map AnyHareSpec.sym hndSyms hS'mem (List.mem_of_getElem? hS) hsymEq.symm
  subst hEqS; cases has; cases hbs
  simpa only [LeanQbe.T.Func.wp, Nat.zero_add] using
    hbodies i ⟨sym', as', r', spec'⟩ hS xs m Q X hspec

/-- **Headline End-to-End Compiler Correctness Theorem (`ClosedModule.toT_ok`, `<= std3`).** -/
public theorem ClosedModule.toT_ok {exports : List FnSig} (M : ClosedModule exports)
    {specs : Tup (fun sig : FnSig => FnSpec sig.1 sig.2) exports}
    (hwf : M.Wf) (hwp : M.Wp specs) :
    ∃ Γ : Env,
      ModuleOk Γ M.toT ∧
      TRel (fun sig spec sym => FnOk Γ sig.1 sig.2 spec sym) specs M.exportSyms := by
  obtain ⟨Fs, hFs⟩ :=
    module_wp_exists_with (hwf.toSim (fun _ _ _ => True) (fun _ _ _ _ => True)) [hareAbortSym] hwp
  exact ⟨envOfSpecs Fs, M.toT_ok_with Fs hwf hFs⟩

end LeanQbe.T.Frontend.Hare
