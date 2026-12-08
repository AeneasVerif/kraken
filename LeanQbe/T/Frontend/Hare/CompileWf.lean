/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Compile
public import LeanQbe.T.Frontend.Hare.Wf
public import LeanQbe.T.WfLemmas

/-!
# PHOAS Well-Formedness Preservation of `Hare.Compile` (`Hare.CompileWf`)

Proves unconditionally (`<= std3`, `0` sorry) that every well-formed Hare expression,
function, and module compiles to a `LeanQbe.T.Wf`-valid typed IR program:
- `compileExpr_wf` / `compileFuncBody_wf`
- `Func.toFunc_wf` / `Func.toFn_wf`
- `ClosedModule.toT_fns_wf`
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Ty Arg Tup TRel Member Sym Ctx ArgRel OpRel Wf WfB Fn Func Expr)

/-! ## 1. Pointwise List Relation & Kripke `Wf` Predicates -/

@[expose] public section

/-- Pointwise binary relation on two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Kripke-monotone relational `Wf` invariant on compiled CPS continuations. -/
def ContWf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (t : HareTy)
    (k₁ : HVar V₁ t → QExpr V₁ L₁ rs) (k₂ : HVar V₂ t → QExpr V₂ L₂ rs) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {x₁ : HVar V₁ t} {x₂ : HVar V₂ t},
    (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    TRel (ArgRel G') x₁ x₂ → LeanQbe.T.Wf G' D' (k₁ x₁) (k₂ x₂)

/-- Kripke-monotone relational `Wf` invariant on compiled `defer` cleanup transformers. -/
def DeferWf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂)
    (d₁ : QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)
    (d₂ : QExpr V₂ L₂ rs → QExpr V₂ L₂ rs) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {e₁ : QExpr V₁ L₁ rs} {e₂ : QExpr V₂ L₂ rs},
    (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    LeanQbe.T.Wf G' D' e₁ e₂ → LeanQbe.T.Wf G' D' (d₁ e₁) (d₂ e₂)

end

public section

theorem ListRel.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg Nat.succ h.length_eq

private theorem ListRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {xs : List α} {ys : List β}, ListRel R xs ys → ListRel S xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons hr hrs => .cons (h _ _ hr) (hrs.imp h)

/-! ## 2. `ArgRel` & `Tup` Structural Lemmas -/

section ArgRelLemmas
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}

private theorem ContWf.weaken {G G' : Ctx V₁ V₂} {D D' : Ctx L₁ L₂} {t : HareTy}
    {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs}
    (hk : ContWf G D t k₁ k₂)
    (hG : ∀ p ∈ G, p ∈ G') (hD : ∀ p ∈ D, p ∈ D') : ContWf G' D' t k₁ k₂ :=
  fun hG' hD' hx => hk (fun _ hp => hG' _ (hG _ hp)) (fun _ hp => hD' _ (hD _ hp)) hx

private theorem DeferWf.weaken {G G' : Ctx V₁ V₂} {D D' : Ctx L₁ L₂}
    {d₁ : QExpr V₁ L₁ rs → QExpr V₁ L₁ rs} {d₂ : QExpr V₂ L₂ rs → QExpr V₂ L₂ rs}
    (hd : DeferWf G D d₁ d₂)
    (hG : ∀ p ∈ G, p ∈ G') (hD : ∀ p ∈ D, p ∈ D') : DeferWf G' D' d₁ d₂ :=
  fun hG' hD' he => hd (fun _ hp => hG' _ (hG _ hp)) (fun _ hp => hD' _ (hD _ hp)) he

private theorem deferWfList_weaken {G G' : Ctx V₁ V₂} {D D' : Ctx L₁ L₂}
    {ds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {ds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    (hds : ListRel (DeferWf G D) ds₁ ds₂)
    (hG : ∀ p ∈ G, p ∈ G') (hD : ∀ p ∈ D, p ∈ D') :
    ListRel (DeferWf G' D') ds₁ ds₂ :=
  hds.imp (fun _ _ hd => hd.weaken hG hD)

private theorem trel_tupAppend {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop} :
    ∀ {as bs : List α} {x₁ : Tup f as} {x₂ : Tup g as} {y₁ : Tup f bs} {y₂ : Tup g bs},
      TRel R x₁ x₂ → TRel R y₁ y₂ → TRel R (tupAppend x₁ y₁) (tupAppend x₂ y₂)
  | [], _, (), (), _, _, .nil, hy => hy
  | _ :: _, _, (_, _), (_, _), _, _, .cons hx hxs, hy => .cons hx (trel_tupAppend hxs hy)

private theorem trel_tupSplit {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop} :
    ∀ {as bs : List α} {z₁ : Tup f (as ++ bs)} {z₂ : Tup g (as ++ bs)},
      TRel R z₁ z₂ →
      TRel R (tupSplit (as := as) (bs := bs) z₁).1 (tupSplit (as := as) (bs := bs) z₂).1 ∧
      TRel R (tupSplit (as := as) (bs := bs) z₁).2 (tupSplit (as := as) (bs := bs) z₂).2
  | [], _, _, _, h => ⟨.nil, h⟩
  | _ :: _, _, (_, _), (_, _), .cons hx hrest =>
      let ⟨h1, h2⟩ := trel_tupSplit hrest
      ⟨.cons hx h1, h2⟩

private theorem trel_tupVarsToArgs {G : Ctx V₁ V₂} :
    ∀ {ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts),
      TRel (ArgRel (Tup.zip xs₁ xs₂ ++ G)) (tupVarsToArgs xs₁) (tupVarsToArgs xs₂)
  | [], (), () => .nil
  | _ :: _, (_, xs₁), (_, xs₂) =>
      .cons (.var List.mem_cons_self)
        (TRel.argRel_weaken (fun _ hp => List.mem_cons_of_mem _ hp)
          (trel_tupVarsToArgs xs₁ xs₂))

private theorem trel_tupValsToImms {G : Ctx V₁ V₂} :
    ∀ {ts : List Ty} (vs : Tup QVal ts),
      TRel (ArgRel G) (tupValsToImms (V := V₁) vs) (tupValsToImms (V := V₂) vs)
  | [], () => .nil
  | t :: _, (v, vs) => .cons (ArgRel.imm (t := t) v) (trel_tupValsToImms vs)

private theorem trel_defaultArgs {G : Ctx V₁ V₂} (ts : List Ty) :
    TRel (ArgRel G) (defaultArgs (V := V₁) ts) (defaultArgs (V := V₂) ts) :=
  trel_tupValsToImms (defaultVals ts)

private theorem trel_constArgs {G : Ctx V₁ V₂} (t : HareTy) (v : Val t) :
    TRel (ArgRel G) (constArgs (V := V₁) t v) (constArgs (V := V₂) t v) :=
  trel_tupValsToImms (encodeVal t v)

private theorem trel_joinArgTup {G : Ctx V₁ V₂} :
    ∀ {as : List HareTy} {xs₁ : Tup (HVar V₁) as} {xs₂ : Tup (HVar V₂) as},
      TRel (fun _ a b => TRel (ArgRel G) a b) xs₁ xs₂ →
      TRel (ArgRel G) (joinArgTup xs₁) (joinArgTup xs₂)
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons hx hxs => trel_tupAppend hx (trel_joinArgTup hxs)

private theorem trel_splitArgTup {G : Ctx V₁ V₂} :
    ∀ (as : List HareTy) {xs₁ : Tup (Arg V₁) (HareTy.toQbeTysList as)}
      {xs₂ : Tup (Arg V₂) (HareTy.toQbeTysList as)},
      TRel (ArgRel G) xs₁ xs₂ →
      TRel (fun _ a b => TRel (ArgRel G) a b) (splitArgTup as xs₁) (splitArgTup as xs₂)
  | [], (), (), .nil => .nil
  | hd :: tl, _, _, h =>
      let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) h
      .cons h1 (trel_splitArgTup tl h2)

private theorem trel_projTupleArgs {G : Ctx V₁ V₂} :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {xs₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts)}
      {xs₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts)},
      TRel (ArgRel G) xs₁ xs₂ →
      TRel (ArgRel G) (projTupleArgs m xs₁) (projTupleArgs m xs₂)
  | hd :: tl, _, .here, _, _, h =>
      (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) h).1
  | hd :: tl, _, .there m, _, _, h =>
      trel_projTupleArgs m (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) h).2

private theorem trel_projStructArgs {G : Ctx V₁ V₂} :
    ∀ {fs : StructFields} {nm : String} {t : HareTy} (m : Member (nm, t) fs)
      {xs₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs)}
      {xs₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs)},
      TRel (ArgRel G) xs₁ xs₂ →
      TRel (ArgRel G) (projStructArgs m xs₁) (projStructArgs m xs₂)
  | (_, hd) :: tl, _, _, .here, _, _, h =>
      (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) h).1
  | (_, hd) :: tl, _, _, .there m, _, _, h =>
      trel_projStructArgs m (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) h).2

private theorem trel_injectTaggedArgs {G : Ctx V₁ V₂} :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {x₁ : HVar V₁ t} {x₂ : HVar V₂ t},
      TRel (ArgRel G) x₁ x₂ →
      TRel (ArgRel G) (injectTaggedArgs m x₁) (injectTaggedArgs m x₂)
  | [_], _, .here, _, _, hx => hx
  | [_], _, .there m, _, _, _ => nomatch m
  | _ :: _ :: _, _, .here, _, _, hx =>
      .cons (ArgRel.imm (t := .bool) true) (trel_tupAppend hx (trel_defaultArgs _))
  | _ :: _ :: _, _, .there m, _, _, hx =>
      .cons (ArgRel.imm (t := .bool) false)
        (trel_tupAppend (trel_defaultArgs _) (trel_injectTaggedArgs m hx))

private theorem trel_singleton_inv {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a : α} {x : Tup f [a]} {y : Tup g [a]} (h : TRel R x y) : R a x.1 y.1 := by
  cases h with | cons hx _ => exact hx

private theorem trel_triple_inv {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a b c : α} {x : Tup f [a, b, c]} {y : Tup g [a, b, c]} (h : TRel R x y) :
    R a x.1 y.1 ∧ R b x.2.1 y.2.1 ∧ R c x.2.2.1 y.2.2.1 := by
  cases h with
  | cons h1 h => cases h with
    | cons h2 h => cases h with
      | cons h3 _ => exact ⟨h1, h2, h3⟩

/-! ## 3. Helper Emitter `Wf` Proofs -/

private theorem withJoin_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t : HareTy}
    {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs}
    {b₁ : (HVar V₁ t → QExpr V₁ L₁ rs) → QExpr V₁ L₁ rs}
    {b₂ : (HVar V₂ t → QExpr V₂ L₂ rs) → QExpr V₂ L₂ rs}
    (hk : ContWf G D t k₁ k₂)
    (hb : ∀ (j₁ : L₁ t.toQbeTys) (j₂ : L₂ t.toQbeTys),
      LeanQbe.T.Wf G (⟨t.toQbeTys, j₁, j₂⟩ :: D)
        (b₁ (fun v => .jump j₁ v)) (b₂ (fun v => .jump j₂ v))) :
    LeanQbe.T.Wf G D (withJoin t k₁ b₁) (withJoin t k₂ b₂) :=
  .group
    (fun (_, ()) (_, ()) =>
      .cons
        (fun xs₁ xs₂ =>
          hk (fun _ hp => List.mem_append_right _ hp)
            (fun _ hp => List.mem_cons_of_mem _ hp)
            (trel_tupVarsToArgs xs₁ xs₂))
        .nil)
    (fun (j₁, ()) (j₂, ()) => hb j₁ j₂)

private theorem withJoinUnit_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {n₁ : QExpr V₁ L₁ rs} {n₂ : QExpr V₂ L₂ rs}
    {b₁ : QExpr V₁ L₁ rs → QExpr V₁ L₁ rs} {b₂ : QExpr V₂ L₂ rs → QExpr V₂ L₂ rs}
    (hn : LeanQbe.T.Wf G D n₁ n₂)
    (hb : ∀ (j₁ : L₁ []) (j₂ : L₂ []),
      LeanQbe.T.Wf G (⟨[], j₁, j₂⟩ :: D) (b₁ (.jump j₁ ())) (b₂ (.jump j₂ ()))) :
    LeanQbe.T.Wf G D (withJoinUnit n₁ b₁) (withJoinUnit n₂ b₂) :=
  .group
    (fun _ _ => .cons (fun () () => hn.weaken_D (fun _ hp => List.mem_cons_of_mem _ hp)) .nil)
    (fun (j₁, ()) (j₂, ()) => hb j₁ j₂)

private theorem withJoinBool2_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {e₁ f₁ : QExpr V₁ L₁ rs} {e₂ f₂ : QExpr V₂ L₂ rs}
    {b₁ : QExpr V₁ L₁ rs → QExpr V₁ L₁ rs → QExpr V₁ L₁ rs}
    {b₂ : QExpr V₂ L₂ rs → QExpr V₂ L₂ rs → QExpr V₂ L₂ rs}
    (he : LeanQbe.T.Wf G D e₁ e₂) (hf : LeanQbe.T.Wf G D f₁ f₂)
    (hb : ∀ (j₁ k₁ : L₁ []) (j₂ k₂ : L₂ []),
      LeanQbe.T.Wf G (⟨[], j₁, j₂⟩ :: ⟨[], k₁, k₂⟩ :: D)
        (b₁ (.jump j₁ ()) (.jump k₁ ())) (b₂ (.jump j₂ ()) (.jump k₂ ()))) :
    LeanQbe.T.Wf G D (withJoinBool2 e₁ f₁ b₁) (withJoinBool2 e₂ f₂ b₂) :=
  .group
    (fun _ _ =>
      .cons
        (fun () () =>
          he.weaken_D (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
        (.cons
          (fun () () =>
            hf.weaken_D (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
          .nil))
    (fun (j₁, k₁, ()) (j₂, k₂, ()) => hb j₁ k₁ j₂ k₂)

private theorem emitAbort_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (reason : AbortReason) :
    LeanQbe.T.Wf (rs := rs) G D (emitAbort reason) (emitAbort reason) :=
  .exit hareAbortSym (.cons (ArgRel.imm (t := qi32) reason.code) .nil)

private theorem emitAddOff_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {b₁ : Arg V₁ qi64} {b₂ : Arg V₂ qi64}
    (hb : ArgRel G qi64 b₁ b₂) (off : Nat)
    {k₁ : Arg V₁ qi64 → QExpr V₁ L₁ rs} {k₂ : Arg V₂ qi64 → QExpr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {a₁ a₂}, (∀ p ∈ G, p ∈ G') → ArgRel G' qi64 a₁ a₂ →
      LeanQbe.T.Wf G' D (k₁ a₁) (k₂ a₂)) :
    LeanQbe.T.Wf G D (emitAddOff b₁ off k₁) (emitAddOff b₂ off k₂) := by
  unfold emitAddOff
  split
  · exact hk (fun _ hp => hp) hb
  · exact .let_ (.mk _ (.cons hb (.cons (ArgRel.imm (t := qi64) _) .nil))) fun (_, ()) (_, ()) =>
      hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)

private theorem emitIntWidthCast_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (signed : Bool) (m n : Nat)
    {x₁ : Arg V₁ (.bits m)} {x₂ : Arg V₂ (.bits m)} (hx : ArgRel G (.bits m) x₁ x₂)
    {k₁ : Arg V₁ (.bits n) → QExpr V₁ L₁ rs} {k₂ : Arg V₂ (.bits n) → QExpr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {r₁ r₂}, (∀ p ∈ G, p ∈ G') → ArgRel G' (.bits n) r₁ r₂ →
      LeanQbe.T.Wf G' D (k₁ r₁) (k₂ r₂)) :
    LeanQbe.T.Wf G D (emitIntWidthCast signed m n x₁ k₁) (emitIntWidthCast signed m n x₂ k₂) := by
  unfold emitIntWidthCast
  split
  · next h => subst h; exact hk (fun _ hp => hp) hx
  · split
    · exact .let_ (.mk _ (.cons hx .nil)) fun (_, ()) (_, ()) =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)
    · exact .let_ (.mk _ (.cons hx .nil)) fun (_, ()) (_, ()) =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)

private theorem emitShiftRaw_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (isLeft : Bool) (lt : IntTy)
    {a₁ : Arg V₁ lt.toQbeTy} {a₂ : Arg V₂ lt.toQbeTy}
    {c₁ : Arg V₁ lt.toQbeTy} {c₂ : Arg V₂ lt.toQbeTy}
    (ha : ArgRel G lt.toQbeTy a₁ a₂) (hc : ArgRel G lt.toQbeTy c₁ c₂)
    {k₁ : Arg V₁ lt.toQbeTy → QExpr V₁ L₁ rs} {k₂ : Arg V₂ lt.toQbeTy → QExpr V₂ L₂ rs}
    (hk : ∀ {G' : Ctx V₁ V₂} {r₁ r₂}, (∀ p ∈ G, p ∈ G') → ArgRel G' lt.toQbeTy r₁ r₂ →
      LeanQbe.T.Wf G' D (k₁ r₁) (k₂ r₂)) :
    LeanQbe.T.Wf G D (emitShiftRaw isLeft lt a₁ c₁ k₁) (emitShiftRaw isLeft lt a₂ c₂ k₂) :=
  .let_ (.mk _ (.cons ha (.cons hc .nil))) fun (_, ()) (_, ()) =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)

private theorem emitShift_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (isLeft : Bool) (lt rt : IntTy)
    {a₁ : Arg V₁ lt.toQbeTy} {a₂ : Arg V₂ lt.toQbeTy}
    {b₁ : Arg V₁ rt.toQbeTy} {b₂ : Arg V₂ rt.toQbeTy}
    (ha : ArgRel G lt.toQbeTy a₁ a₂) (hb : ArgRel G rt.toQbeTy b₁ b₂)
    {k₁ : Arg V₁ lt.toQbeTy → QExpr V₁ L₁ rs} {k₂ : Arg V₂ lt.toQbeTy → QExpr V₂ L₂ rs}
    (hk : ContWf G D (.int lt) (fun r => k₁ r.1) (fun r => k₂ r.1)) :
    LeanQbe.T.Wf G D (emitShift isLeft lt rt a₁ b₁ k₁) (emitShift isLeft lt rt a₂ b₂ k₂) := by
  unfold emitShift
  split
  · refine withJoin_wf hk fun _ _ => ?_
    refine .let_ (.mk _ (.cons hb (.cons (ArgRel.imm (t := rt.toQbeTy) 0#rt.width) .nil)))
      fun (_, ()) (_, ()) => .jnz (.var List.mem_cons_self) ?_ ?_
    · refine .let_ (.mk _ (.cons (hb.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) .nil))
        fun (_, ()) (_, ()) =>
        emitIntWidthCast_wf false rt.width lt.width (.var List.mem_cons_self) fun hG hc =>
          emitShiftRaw_wf (!isLeft) lt
            (ha.weaken (fun _ hp => hG _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))) hc
            fun _ hr => .jump List.mem_cons_self (.cons hr .nil)
    · refine emitIntWidthCast_wf false rt.width lt.width
        (hb.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) fun hG hc =>
        emitShiftRaw_wf isLeft lt
          (ha.weaken (fun _ hp => hG _ (List.mem_cons_of_mem _ hp))) hc
          fun _ hr => .jump List.mem_cons_self (.cons hr .nil)
  · refine emitIntWidthCast_wf false rt.width lt.width hb fun hG hc =>
      emitShiftRaw_wf isLeft lt (ha.weaken hG) hc fun hG2 hr =>
        hk (fun _ hp => hG2 _ (hG _ hp)) (fun _ hp => hp) (.cons hr .nil)

private theorem emitUnOp_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b : HareTy} (op : UnOp a b)
    {x₁ : HVar V₁ a} {x₂ : HVar V₂ a} (hx : TRel (ArgRel G) x₁ x₂)
    {k₁ : HVar V₁ b → QExpr V₁ L₁ rs} {k₂ : HVar V₂ b → QExpr V₂ L₂ rs}
    (hk : ContWf G D b k₁ k₂) :
    LeanQbe.T.Wf G D (emitUnOp op x₁ k₁) (emitUnOp op x₂ k₂) := by
  cases op with
  | intNeg _ | bitNot _ | boolNot =>
      exact .let_ (.mk _ (.cons (trel_singleton_inv hx) .nil)) fun (_, ()) (_, ()) =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
          (.cons (.var List.mem_cons_self) .nil)

private theorem emitBinOp_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b c : HareTy} (op : BinOp a b c)
    {x₁ : HVar V₁ a} {x₂ : HVar V₂ a} {y₁ : HVar V₁ b} {y₂ : HVar V₂ b}
    (hx : TRel (ArgRel G) x₁ x₂) (hy : TRel (ArgRel G) y₁ y₂)
    {k₁ : HVar V₁ c → QExpr V₁ L₁ rs} {k₂ : HVar V₂ c → QExpr V₂ L₂ rs}
    (hk : ContWf G D c k₁ k₂) :
    LeanQbe.T.Wf G D (emitBinOp op x₁ y₁ k₁) (emitBinOp op x₂ y₂ k₂) := by
  cases op with
  | shl lt rt =>
      exact emitShift_wf true lt rt (trel_singleton_inv hx) (trel_singleton_inv hy)
        fun hG hD hr => hk hG hD hr
  | shr lt rt =>
      exact emitShift_wf false lt rt (trel_singleton_inv hx) (trel_singleton_inv hy)
        fun hG hD hr => hk hG hD hr
  | boolEq =>
      exact .let_ (.mk _ (.cons (trel_singleton_inv hx) (.cons (trel_singleton_inv hy) .nil)))
        fun (_, ()) (_, ()) =>
        .let_ (.mk _ (.cons (.var List.mem_cons_self) .nil)) fun (_, ()) (_, ()) =>
          hk (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
  | _ =>
      exact .let_ (.mk _ (.cons (trel_singleton_inv hx) (.cons (trel_singleton_inv hy) .nil)))
        fun (_, ()) (_, ()) =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
          (.cons (.var List.mem_cons_self) .nil)

private theorem emitTaggedNarrow_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {x₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ts)}
      {x₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ts)},
      TRel (ArgRel G) x₁ x₂ →
      ∀ {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs},
        ContWf G D t k₁ k₂ →
        LeanQbe.T.Wf G D (emitTaggedNarrow m x₁ k₁) (emitTaggedNarrow m x₂ k₂)
  | [_], _, .here, _, _, hx, _, _, hk => hk (fun _ hp => hp) (fun _ hp => hp) hx
  | [_], _, .there m, _, _, _, _, _, _ => nomatch m
  | hd :: u :: ms, _, .here, (_, _), (_, _), .cons ht hr, _, _, hk =>
      .jnz ht
        (hk (fun _ hp => hp) (fun _ hp => hp)
          (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr).1)
        (emitAbort_wf .typeAssertFail)
  | hd :: u :: ms, _, .there m, (_, _), (_, _), .cons ht hr, _, _, hk =>
      .jnz ht
        (emitAbort_wf .typeAssertFail)
        (emitTaggedNarrow_wf m
          (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr).2 hk)

private theorem emitCastOp_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b : HareTy} (op : CastOp a b)
    {x₁ : HVar V₁ a} {x₂ : HVar V₂ a} (hx : TRel (ArgRel G) x₁ x₂)
    {k₁ : HVar V₁ b → QExpr V₁ L₁ rs} {k₂ : HVar V₂ b → QExpr V₂ L₂ rs}
    (hk : ContWf G D b k₁ k₂) :
    LeanQbe.T.Wf G D (emitCastOp op x₁ k₁) (emitCastOp op x₂ k₂) := by
  cases op with
  | intCast src dst =>
      exact emitIntWidthCast_wf src.isSigned src.width dst.width (trel_singleton_inv hx)
        fun hG hr => hk hG (fun _ hp => hp) (.cons hr .nil)
  | nullableToPtr _ =>
      have hx' := trel_singleton_inv hx
      refine .let_ (.mk _ (.cons hx' (.cons (ArgRel.imm (t := qi64) 0#64) .nil)))
        fun (_, ()) (_, ()) =>
        .jnz (.var List.mem_cons_self) (emitAbort_wf .nullCastFail)
          (hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (hx'.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) .nil))
  | nullToNullable _ =>
      exact hk (fun _ hp => hp) (fun _ hp => hp) (.cons (ArgRel.imm (t := qi64) 0#64) .nil)
  | taggedWiden m =>
      exact hk (fun _ hp => hp) (fun _ hp => hp) (trel_injectTaggedArgs m hx)
  | taggedNarrow m =>
      exact emitTaggedNarrow_wf m hx hk
  | _ =>
      exact hk (fun _ hp => hp) (fun _ hp => hp) hx

private theorem emitIsType_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {x₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ts)}
      {x₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ts)},
      TRel (ArgRel G) x₁ x₂ →
      ∀ {k₁ : Arg V₁ .bool → QExpr V₁ L₁ rs} {k₂ : Arg V₂ .bool → QExpr V₂ L₂ rs},
        ContWf G D .bool (fun r => k₁ r.1) (fun r => k₂ r.1) →
        LeanQbe.T.Wf G D (emitIsType m x₁ k₁) (emitIsType m x₂ k₂)
  | [_], _, .here, _, _, _, _, _, hk =>
      hk (fun _ hp => hp) (fun _ hp => hp) (.cons (ArgRel.imm (t := .bool) true) .nil)
  | [_], _, .there m, _, _, _, _, _, _ => nomatch m
  | _ :: _ :: _, _, .here, (_, _), (_, _), .cons ht _, _, _, hk =>
      hk (fun _ hp => hp) (fun _ hp => hp) (.cons ht .nil)
  | hd :: u :: ms, _, .there m, (_, _), (_, _), .cons ht hr, _, _, hk =>
      withJoin_wf hk fun _ _ =>
        .jnz ht
          (.jump List.mem_cons_self (.cons (ArgRel.imm (t := .bool) false) .nil))
          (emitIsType_wf m
            (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr).2
            (fun _ hD hr' => .jump (hD _ List.mem_cons_self) hr'))

mutual
  private theorem emitEqBranch_wf :
      ∀ (t : HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {x₁ : HVar V₁ t} {x₂ : HVar V₂ t} (pat : Val t)
        {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
        TRel (ArgRel G) x₁ x₂ →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D e₁ e₂) →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D n₁ n₂) →
        LeanQbe.T.Wf G D (emitEqBranch t x₁ pat e₁ n₁) (emitEqBranch t x₂ pat e₂ n₂)
    | .int it, _, _, (_, ()), (_, ()), pat, _, _, _, _, .cons hx .nil, he, hn =>
        .let_ (.mk _ (.cons hx (.cons (ArgRel.imm (t := it.toQbeTy) pat) .nil))) fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (he (fun _ hp => List.mem_cons_of_mem _ hp))
            (hn (fun _ hp => List.mem_cons_of_mem _ hp))
    | .bool, _, _, (_, ()), (_, ()), pat, _, _, _, _, .cons hx .nil, he, hn => by
        cases pat
        · exact .jnz hx (hn (fun _ hp => hp)) (he (fun _ hp => hp))
        · exact .jnz hx (he (fun _ hp => hp)) (hn (fun _ hp => hp))
    | .rune, _, _, (_, ()), (_, ()), pat, _, _, _, _, .cons hx .nil, he, hn =>
        .let_ (.mk _ (.cons hx (.cons (ArgRel.imm (t := qi32) pat) .nil))) fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (he (fun _ hp => List.mem_cons_of_mem _ hp))
            (hn (fun _ hp => List.mem_cons_of_mem _ hp))
    | .void, _, _, (), (), (), _, _, _, _, .nil, he, _ => he (fun _ hp => hp)
    | .done, _, _, (), (), (), _, _, _, _, .nil, he, _ => he (fun _ hp => hp)
    | .never, _, _, (), (), pat, _, _, _, _, _, _, _ => nomatch pat
    | .null, _, _, (), (), (), _, _, _, _, .nil, he, _ => he (fun _ hp => hp)
    | .ptr _, _, _, (_, ()), (_, ()), pat, _, _, _, _, .cons hx .nil, he, hn =>
        .let_ (.mk _ (.cons hx (.cons (ArgRel.imm (t := qi64) pat.addr) .nil))) fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (he (fun _ hp => List.mem_cons_of_mem _ hp))
            (hn (fun _ hp => List.mem_cons_of_mem _ hp))
    | .nullablePtr _, _, _, (_, ()), (_, ()), pat, _, _, _, _, .cons hx .nil, he, hn =>
        .let_ (.mk _ (.cons hx (.cons (ArgRel.imm (t := qi64) (nullablePtrAddr pat)) .nil)))
          fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (he (fun _ hp => List.mem_cons_of_mem _ hp))
            (hn (fun _ hp => List.mem_cons_of_mem _ hp))
    | .slice _, _, _, (_, _, _, ()), (_, _, _, ()), pat, _, _, _, _,
        .cons hd (.cons hl (.cons hc .nil)), he, hn =>
        .let_ (.mk _ (.cons hd (.cons (ArgRel.imm (t := qi64) pat.dataAddr) .nil))) fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (.let_ (.mk _ (.cons (hl.weaken (fun _ hp => List.mem_cons_of_mem _ hp))
                (.cons (ArgRel.imm (t := qi64) pat.len) .nil))) fun _ _ =>
              .jnz (.var List.mem_cons_self)
                (.let_ (.mk _ (.cons (hc.weaken (fun _ hp =>
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
                    (.cons (ArgRel.imm (t := qi64) pat.cap) .nil))) fun _ _ =>
                  .jnz (.var List.mem_cons_self)
                    (he (fun _ hp => List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
                    (hn (fun _ hp => List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))))
                (hn (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
            (hn (fun _ hp => List.mem_cons_of_mem _ hp))
    | .err t, _, _, _, _, pat, _, _, _, _, hx, he, hn => emitEqBranch_wf t pat hx he hn
    | .alias _ t, _, _, _, _, pat, _, _, _, _, hx, he, hn => emitEqBranch_wf t pat hx he hn
    | .tuple ts, _, _, _, _, pat, _, _, _, _, hx, he, hn => emitEqBranchTuple_wf ts pat hx he hn
    | .struct _ _ fs, _, _, _, _, pat, _, _, _, _, hx, he, hn =>
        emitEqBranchStruct_wf fs pat hx he hn
    | .tagged ms, _, _, _, _, pat, _, _, _, _, hx, he, hn =>
        emitEqBranchTagged_wf ms pat hx he hn

  private theorem emitEqBranchTuple_wf :
      ∀ (ts : List HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {x₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts)}
        {x₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts)} (pat : ValTuple ts)
        {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
        TRel (ArgRel G) x₁ x₂ →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D e₁ e₂) →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D n₁ n₂) →
        LeanQbe.T.Wf G D (emitEqBranchTuple ts x₁ pat e₁ n₁) (emitEqBranchTuple ts x₂ pat e₂ n₂)
    | [], _, _, (), (), (), _, _, _, _, .nil, he, _ => he (fun _ hp => hp)
    | hd :: tl, _, _, _, _, (p, ps), _, _, _, _, hx, he, hn =>
        let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) hx
        emitEqBranch_wf hd p h1
          (fun hG => emitEqBranchTuple_wf tl ps (TRel.argRel_weaken hG h2)
            (fun hG2 => he (fun _ hp => hG2 _ (hG _ hp)))
            (fun hG2 => hn (fun _ hp => hG2 _ (hG _ hp))))
          hn

  private theorem emitEqBranchStruct_wf :
      ∀ (fs : StructFields) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {x₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs)}
        {x₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs)} (pat : ValStruct fs)
        {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
        TRel (ArgRel G) x₁ x₂ →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D e₁ e₂) →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D n₁ n₂) →
        LeanQbe.T.Wf G D (emitEqBranchStruct fs x₁ pat e₁ n₁) (emitEqBranchStruct fs x₂ pat e₂ n₂)
    | [], _, _, (), (), (), _, _, _, _, .nil, he, _ => he (fun _ hp => hp)
    | (_, hd) :: tl, _, _, _, _, (p, ps), _, _, _, _, hx, he, hn =>
        let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) hx
        emitEqBranch_wf hd p h1
          (fun hG => emitEqBranchStruct_wf tl ps (TRel.argRel_weaken hG h2)
            (fun hG2 => he (fun _ hp => hG2 _ (hG _ hp)))
            (fun hG2 => hn (fun _ hp => hG2 _ (hG _ hp))))
          hn

  private theorem emitEqBranchTagged_wf :
      ∀ (ms : List HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {x₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ms)}
        {x₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ms)} (pat : ValTagged ms)
        {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
        TRel (ArgRel G) x₁ x₂ →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D e₁ e₂) →
        (∀ {G'}, (∀ p ∈ G, p ∈ G') → LeanQbe.T.Wf G' D n₁ n₂) →
        LeanQbe.T.Wf G D (emitEqBranchTagged ms x₁ pat e₁ n₁) (emitEqBranchTagged ms x₂ pat e₂ n₂)
    | [], _, _, (), (), pat, _, _, _, _, _, _, _ => nomatch pat
    | [t], _, _, _, _, .inl p, _, _, _, _, hx, he, hn => emitEqBranch_wf t p hx he hn
    | [_], _, _, _, _, .inr e, _, _, _, _, _, _, _ => nomatch e
    | hd :: u :: ms, _, _, (_, _), (_, _), .inl p, _, _, _, _, .cons ht hr, he, hn =>
        .jnz ht
          (emitEqBranch_wf hd p
            (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr).1
            he hn)
          (hn (fun _ hp => hp))
    | hd :: u :: ms, _, _, (_, _), (_, _), .inr r, _, _, _, _, .cons ht hr, he, hn =>
        .jnz ht
          (hn (fun _ hp => hp))
          (emitEqBranchTagged_wf (u :: ms) r
            (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr).2
            he hn)
end

mutual
  private theorem emitLoadHare_wf :
      ∀ (t : HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
        {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → ContWf G D t k₁ k₂ →
        LeanQbe.T.Wf G D (emitLoadHare t a₁ k₁) (emitLoadHare t a₂ k₂)
    | .int _, _, _, _, _, _, _, ha, hk =>
        .load _ ha fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
    | .bool, _, _, _, _, _, _, ha, hk =>
        .load _ ha fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
    | .rune, _, _, _, _, _, _, ha, hk =>
        .load _ ha fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
    | .void, _, _, _, _, _, _, _, hk => hk (fun _ hp => hp) (fun _ hp => hp) .nil
    | .done, _, _, _, _, _, _, _, hk => hk (fun _ hp => hp) (fun _ hp => hp) .nil
    | .never, _, _, _, _, _, _, _, _ => .hlt
    | .null, _, _, _, _, _, _, _, hk => hk (fun _ hp => hp) (fun _ hp => hp) .nil
    | .ptr _, _, _, _, _, _, _, ha, hk =>
        .load _ ha fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
    | .nullablePtr _, _, _, _, _, _, _, ha, hk =>
        .load _ ha fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
    | .slice _, _, _, _, _, _, _, ha, hk =>
        .load qi64 ha fun _ _ =>
        .let_ (.mk _ (.cons (ha.weaken (fun _ hp => List.mem_cons_of_mem _ hp))
            (.cons (ArgRel.imm (t := qi64) 8#64) .nil))) fun _ _ =>
        .load qi64 (.var List.mem_cons_self) fun _ _ =>
        .let_ (.mk _ (.cons (ha.weaken (fun _ hp =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))))
            (.cons (ArgRel.imm (t := qi64) 16#64) .nil))) fun _ _ =>
        .load qi64 (.var List.mem_cons_self) fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))))
            (fun _ hp => hp)
            (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
              (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                (.cons (.var List.mem_cons_self) .nil)))
    | .err t, _, _, _, _, _, _, ha, hk => emitLoadHare_wf t ha hk
    | .alias _ t, _, _, _, _, _, _, ha, hk => emitLoadHare_wf t ha hk
    | .tuple ts, _, _, _, _, _, _, ha, hk => emitLoadTuple_wf 0 ts ha hk
    | .struct _ packed fs, _, _, _, _, _, _, ha, hk => emitLoadStruct_wf packed 0 fs ha hk
    | .tagged ms, _, _, _, _, _, _, ha, hk =>
        withJoin_wf hk fun _ _ =>
          .load qi32 ha fun _ _ =>
            emitLoadTagged_wf ms (ha.weaken (fun _ hp => List.mem_cons_of_mem _ hp))
              (.var List.mem_cons_self)
              (fun _ hD hr => .jump (hD _ List.mem_cons_self) hr)

  private theorem emitLoadTuple_wf :
      ∀ (cursor : Nat) (ts : List HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
        {k₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts) → QExpr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts) → QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → ContWf G D (.tuple ts) k₁ k₂ →
        LeanQbe.T.Wf G D (emitLoadTuple a₁ cursor ts k₁) (emitLoadTuple a₂ cursor ts k₂)
    | _, [], _, _, _, _, _, _, _, hk => hk (fun _ hp => hp) (fun _ hp => hp) .nil
    | cursor, hd :: tl, _, _, _, _, _, _, ha, hk =>
        emitAddOff_wf ha (alignUp cursor hd.align) fun hG1 hea =>
          emitLoadHare_wf hd hea fun hG2 hD2 hv =>
            emitLoadTuple_wf (alignUp cursor hd.align + hd.byteSize) tl
              (ha.weaken (fun _ hp => hG2 _ (hG1 _ hp)))
              (fun hG3 hD3 hvs =>
                hk (fun _ hp => hG3 _ (hG2 _ (hG1 _ hp))) (fun _ hp => hD3 _ (hD2 _ hp))
                  (trel_tupAppend (TRel.argRel_weaken hG3 hv) hvs))

  private theorem emitLoadStruct_wf :
      ∀ (packed : Bool) (cursor : Nat) (fs : StructFields) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
        {k₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs) → QExpr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs) → QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → ContWf G D (.struct "" packed fs) k₁ k₂ →
        LeanQbe.T.Wf G D (emitLoadStruct packed a₁ cursor fs k₁)
          (emitLoadStruct packed a₂ cursor fs k₂)
    | _, _, [], _, _, _, _, _, _, _, hk => hk (fun _ hp => hp) (fun _ hp => hp) .nil
    | packed, cursor, (_, hd) :: tl, _, _, _, _, _, _, ha, hk =>
        let off := if packed then cursor else alignUp cursor hd.align
        emitAddOff_wf ha off fun hG1 hea =>
          emitLoadHare_wf hd hea fun hG2 hD2 hv =>
            emitLoadStruct_wf packed (off + hd.byteSize) tl
              (ha.weaken (fun _ hp => hG2 _ (hG1 _ hp)))
              (fun hG3 hD3 hvs =>
                hk (fun _ hp => hG3 _ (hG2 _ (hG1 _ hp))) (fun _ hp => hD3 _ (hD2 _ hp))
                  (trel_tupAppend (TRel.argRel_weaken hG3 hv) hvs))

  private theorem emitLoadTagged_wf :
      ∀ (ms : List HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64} {t₁ : Arg V₁ qi32} {t₂ : Arg V₂ qi32}
        {k₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ms) → QExpr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ms) → QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → ArgRel G qi32 t₁ t₂ → ContWf G D (.tagged ms) k₁ k₂ →
        LeanQbe.T.Wf G D (emitLoadTagged a₁ t₁ ms k₁) (emitLoadTagged a₂ t₂ ms k₂)
    | [], _, _, _, _, _, _, _, _, _, _, _ => .hlt
    | [t], _, _, _, _, _, _, _, _, ha, ht, hk =>
        .let_ (.mk _ (.cons (ArgRel.imm (t := qi32) t.typeId) (.cons ht .nil))) fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (emitAddOff_wf (ha.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) (alignUp 4 t.align)
              fun hG1 hea =>
                emitLoadHare_wf t hea
                  (hk.weaken (fun _ hp => hG1 _ (List.mem_cons_of_mem _ hp)) (fun _ hp => hp)))
            .hlt
    | hd :: u :: ms, _, _, _, _, _, _, _, _, ha, ht, hk =>
        .let_ (.mk _ (.cons (ArgRel.imm (t := qi32) hd.typeId) (.cons ht .nil))) fun _ _ =>
          .jnz (.var List.mem_cons_self)
            (emitAddOff_wf (ha.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) (alignUp 4 hd.align)
              fun hG1 hea =>
                emitLoadHare_wf hd hea fun hG2 hD2 hv =>
                  hk (fun _ hp => hG2 _ (hG1 _ (List.mem_cons_of_mem _ hp))) hD2
                    (.cons (ArgRel.imm (t := .bool) true) (trel_tupAppend hv (trel_defaultArgs _))))
            (emitLoadTagged_wf (u :: ms)
              (ha.weaken (fun _ hp => List.mem_cons_of_mem _ hp))
              (ht.weaken (fun _ hp => List.mem_cons_of_mem _ hp))
              (fun hG2 hD2 hr =>
                hk (fun _ hp => hG2 _ (List.mem_cons_of_mem _ hp)) hD2
                  (.cons (ArgRel.imm (t := .bool) false) (trel_tupAppend (trel_defaultArgs _) hr))))
end

mutual
  private theorem emitStoreHare_wf :
      ∀ (t : HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64} {v₁ : HVar V₁ t} {v₂ : HVar V₂ t}
        {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ →
        (∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → LeanQbe.T.Wf G' D' k₁ k₂) →
        LeanQbe.T.Wf G D (emitStoreHare t a₁ v₁ k₁) (emitStoreHare t a₂ v₂ k₂)
    | .int _, _, _, _, _, (_, ()), (_, ()), _, _, ha, .cons hv .nil, hk =>
        .store hv ha (hk (fun _ hp => hp) (fun _ hp => hp))
    | .bool, _, _, _, _, (_, ()), (_, ()), _, _, ha, .cons hv .nil, hk =>
        .store hv ha (hk (fun _ hp => hp) (fun _ hp => hp))
    | .rune, _, _, _, _, (_, ()), (_, ()), _, _, ha, .cons hv .nil, hk =>
        .store hv ha (hk (fun _ hp => hp) (fun _ hp => hp))
    | .void, _, _, _, _, (), (), _, _, _, .nil, hk => hk (fun _ hp => hp) (fun _ hp => hp)
    | .done, _, _, _, _, (), (), _, _, _, .nil, hk => hk (fun _ hp => hp) (fun _ hp => hp)
    | .never, _, _, _, _, (), (), _, _, _, _, _ => .hlt
    | .null, _, _, _, _, (), (), _, _, ha, .nil, hk =>
        .store (ArgRel.imm (t := qi64) 0#64) ha (hk (fun _ hp => hp) (fun _ hp => hp))
    | .ptr _, _, _, _, _, (_, ()), (_, ()), _, _, ha, .cons hv .nil, hk =>
        .store hv ha (hk (fun _ hp => hp) (fun _ hp => hp))
    | .nullablePtr _, _, _, _, _, (_, ()), (_, ()), _, _, ha, .cons hv .nil, hk =>
        .store hv ha (hk (fun _ hp => hp) (fun _ hp => hp))
    | .slice _, _, _, _, _, (_, _, _, ()), (_, _, _, ()), _, _, ha,
        .cons hd (.cons hl (.cons hc .nil)), hk =>
        .store hd ha <|
        .let_ (.mk _ (.cons ha (.cons (ArgRel.imm (t := qi64) 8#64) .nil))) fun _ _ =>
        .store (hl.weaken (fun _ hp => List.mem_cons_of_mem _ hp)) (.var List.mem_cons_self) <|
        .let_ (.mk _ (.cons (ha.weaken (fun _ hp => List.mem_cons_of_mem _ hp))
            (.cons (ArgRel.imm (t := qi64) 16#64) .nil))) fun _ _ =>
        .store (hc.weaken (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
          (.var List.mem_cons_self)
          (hk (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) (fun _ hp => hp))
    | .err t, _, _, _, _, _, _, _, _, ha, hv, hk => emitStoreHare_wf t ha hv hk
    | .alias _ t, _, _, _, _, _, _, _, _, ha, hv, hk => emitStoreHare_wf t ha hv hk
    | .tuple ts, _, _, _, _, _, _, _, _, ha, hv, hk => emitStoreTuple_wf 0 ts ha hv hk
    | .struct _ packed fs, _, _, _, _, _, _, _, _, ha, hv, hk =>
        emitStoreStruct_wf packed 0 fs ha hv hk
    | .tagged ms, _, _, _, _, _, _, _, _, ha, hv, hk =>
        withJoinUnit_wf (hk (fun _ hp => hp) (fun _ hp => hp)) fun _ _ =>
          emitStoreTagged_wf ms ha hv (fun _ hD => .jump (hD _ List.mem_cons_self) .nil)

  private theorem emitStoreTuple_wf :
      ∀ (cursor : Nat) (ts : List HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
        {v₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts)}
        {v₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts)}
        {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ →
        (∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → LeanQbe.T.Wf G' D' k₁ k₂) →
        LeanQbe.T.Wf G D (emitStoreTuple a₁ cursor ts v₁ k₁) (emitStoreTuple a₂ cursor ts v₂ k₂)
    | _, [], _, _, _, _, (), (), _, _, _, .nil, hk => hk (fun _ hp => hp) (fun _ hp => hp)
    | cursor, hd :: tl, _, _, _, _, _, _, _, _, ha, hv, hk =>
        let off := alignUp cursor hd.align
        let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) hv
        emitAddOff_wf ha off fun hG1 hea =>
          emitStoreHare_wf hd hea (TRel.argRel_weaken hG1 h1) fun hG2 hD2 =>
            emitStoreTuple_wf (off + hd.byteSize) tl
              (ha.weaken (fun _ hp => hG2 _ (hG1 _ hp)))
              (TRel.argRel_weaken (fun _ hp => hG2 _ (hG1 _ hp)) h2)
              (fun hG3 hD3 => hk (fun _ hp => hG3 _ (hG2 _ (hG1 _ hp)))
                (fun _ hp => hD3 _ (hD2 _ hp)))

  private theorem emitStoreStruct_wf :
      ∀ (packed : Bool) (cursor : Nat) (fs : StructFields) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
        {v₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs)}
        {v₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs)}
        {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ →
        (∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → LeanQbe.T.Wf G' D' k₁ k₂) →
        LeanQbe.T.Wf G D (emitStoreStruct packed a₁ cursor fs v₁ k₁)
          (emitStoreStruct packed a₂ cursor fs v₂ k₂)
    | _, _, [], _, _, _, _, (), (), _, _, _, .nil, hk => hk (fun _ hp => hp) (fun _ hp => hp)
    | packed, cursor, (_, hd) :: tl, _, _, _, _, _, _, _, _, ha, hv, hk =>
        let off := if packed then cursor else alignUp cursor hd.align
        let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) hv
        emitAddOff_wf ha off fun hG1 hea =>
          emitStoreHare_wf hd hea (TRel.argRel_weaken hG1 h1) fun hG2 hD2 =>
            emitStoreStruct_wf packed (off + hd.byteSize) tl
              (ha.weaken (fun _ hp => hG2 _ (hG1 _ hp)))
              (TRel.argRel_weaken (fun _ hp => hG2 _ (hG1 _ hp)) h2)
              (fun hG3 hD3 => hk (fun _ hp => hG3 _ (hG2 _ (hG1 _ hp)))
                (fun _ hp => hD3 _ (hD2 _ hp)))

  private theorem emitStoreTagged_wf :
      ∀ (ms : List HareTy) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
        {v₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ms)}
        {v₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ms)}
        {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
        ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ →
        (∀ {G' D'}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') → LeanQbe.T.Wf G' D' k₁ k₂) →
        LeanQbe.T.Wf G D (emitStoreTagged a₁ ms v₁ k₁) (emitStoreTagged a₂ ms v₂ k₂)
    | [], _, _, _, _, (), (), _, _, _, _, _ => .hlt
    | [t], _, _, _, _, _, _, _, _, ha, hv, hk =>
        .store (ArgRel.imm (t := qi32) t.typeId) ha <|
          emitAddOff_wf ha (alignUp 4 t.align) fun hG1 hea =>
            emitStoreHare_wf t hea (TRel.argRel_weaken hG1 hv) fun hG2 hD2 =>
              hk (fun _ hp => hG2 _ (hG1 _ hp)) hD2
    | hd :: u :: ms, _, _, _, _, (_, _), (_, _), _, _, ha, .cons ht hr, hk =>
        let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr
        .jnz ht
          (.store (ArgRel.imm (t := qi32) hd.typeId) ha <|
            emitAddOff_wf ha (alignUp 4 hd.align) fun hG1 hea =>
              emitStoreHare_wf hd hea (TRel.argRel_weaken hG1 h1) fun hG2 hD2 =>
                hk (fun _ hp => hG2 _ (hG1 _ hp)) hD2)
          (emitStoreTagged_wf (u :: ms) ha h2 hk)
end

private theorem sliceIndexBody_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {elemTy : HareTy}
    {d₁ l₁ i₁ : Arg V₁ qi64} {d₂ l₂ i₂ : Arg V₂ qi64}
    (hd : ArgRel G qi64 d₁ d₂) (hl : ArgRel G qi64 l₁ l₂) (hi : ArgRel G qi64 i₁ i₂)
    {k₁ : HVar V₁ elemTy → QExpr V₁ L₁ rs} {k₂ : HVar V₂ elemTy → QExpr V₂ L₂ rs}
    (hk : ContWf G D elemTy k₁ k₂) :
    LeanQbe.T.Wf G D
      (.let_ (op2 (.cmp .ult qi64) i₁ l₁) fun (inB, ()) =>
       .jnz (.var inB)
         (.let_ (op2 (.mul qi64) i₁ (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
          .let_ (op2 (.add qi64) d₁ (.var off)) fun (ea, ()) => emitLoadHare elemTy (.var ea) k₁)
         (emitAbort .indexOob))
      (.let_ (op2 (.cmp .ult qi64) i₂ l₂) fun (inB, ()) =>
       .jnz (.var inB)
         (.let_ (op2 (.mul qi64) i₂ (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
          .let_ (op2 (.add qi64) d₂ (.var off)) fun (ea, ()) => emitLoadHare elemTy (.var ea) k₂)
         (emitAbort .indexOob)) :=
  .let_ (.mk _ (.cons hi (.cons hl .nil))) fun _ _ =>
  .jnz (.var List.mem_cons_self)
    (.let_ (.mk _ (.cons (hi.weaken (fun _ q => List.mem_cons_of_mem _ q))
        (.cons (ArgRel.imm (t := qi64) _) .nil))) fun _ _ =>
     .let_ (.mk _ (.cons (hd.weaken (fun _ q =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))
        (.cons (.var List.mem_cons_self) .nil))) fun _ _ =>
      emitLoadHare_wf elemTy (.var List.mem_cons_self)
        (hk.weaken (fun _ q => List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))) (fun _ q => q)))
    (emitAbort_wf .indexOob)

private theorem sliceStoreWrite_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {elemTy : HareTy}
    {d₁ i₁ : Arg V₁ qi64} {d₂ i₂ : Arg V₂ qi64}
    {v₁ : HVar V₁ elemTy} {v₂ : HVar V₂ elemTy}
    (hd : ArgRel G qi64 d₁ d₂) (hi : ArgRel G qi64 i₁ i₂)
    (hv : TRel (ArgRel G) v₁ v₂)
    {k₁ : HVar V₁ .void → QExpr V₁ L₁ rs} {k₂ : HVar V₂ .void → QExpr V₂ L₂ rs}
    (hk : ContWf G D .void k₁ k₂) :
    LeanQbe.T.Wf G D
      (.let_ (op2 (.mul qi64) i₁ (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
       .let_ (op2 (.add qi64) d₁ (.var off)) fun (ea, ()) =>
         emitStoreHare elemTy (.var ea) v₁ (k₁ ()))
      (.let_ (op2 (.mul qi64) i₂ (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
       .let_ (op2 (.add qi64) d₂ (.var off)) fun (ea, ()) =>
         emitStoreHare elemTy (.var ea) v₂ (k₂ ())) :=
  .let_ (.mk _ (.cons hi (.cons (ArgRel.imm (t := qi64) _) .nil))) fun _ _ =>
  .let_ (.mk _ (.cons (hd.weaken (fun _ q => List.mem_cons_of_mem _ q))
      (.cons (.var List.mem_cons_self) .nil))) fun _ _ =>
    emitStoreHare_wf elemTy (.var List.mem_cons_self)
      (TRel.argRel_weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)) hv)
      fun hG hD => hk (fun _ q => hG _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))
        hD .nil

private theorem subsliceBody_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {elemTy : HareTy}
    {d₁ l₁ c₁ lo₁ hi₁ : Arg V₁ qi64} {d₂ l₂ c₂ lo₂ hi₂ : Arg V₂ qi64}
    (hd : ArgRel G qi64 d₁ d₂) (hl : ArgRel G qi64 l₁ l₂) (hc : ArgRel G qi64 c₁ c₂)
    (hlo : ArgRel G qi64 lo₁ lo₂) (hhi : ArgRel G qi64 hi₁ hi₂)
    {k₁ : HVar V₁ (.slice elemTy) → QExpr V₁ L₁ rs}
    {k₂ : HVar V₂ (.slice elemTy) → QExpr V₂ L₂ rs}
    (hk : ContWf G D (.slice elemTy) k₁ k₂) :
    LeanQbe.T.Wf G D
      (.let_ (op2 (.cmp .ule qi64) lo₁ hi₁) fun (ok1, ()) =>
       .let_ (op2 (.cmp .ule qi64) hi₁ l₁) fun (ok2, ()) =>
       .let_ (op2 (.and .bool) (.var ok1) (.var ok2)) fun (ok, ()) =>
       .jnz (.var ok)
         (.let_ (op2 (.mul qi64) lo₁ (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
          .let_ (op2 (.add qi64) d₁ (.var off)) fun (d', ()) =>
          .let_ (op2 (.sub qi64) hi₁ lo₁) fun (l', ()) =>
          .let_ (op2 (.sub qi64) c₁ lo₁) fun (c', ()) =>
            k₁ (.var d', .var l', .var c', ()))
         (emitAbort .sliceOob))
      (.let_ (op2 (.cmp .ule qi64) lo₂ hi₂) fun (ok1, ()) =>
       .let_ (op2 (.cmp .ule qi64) hi₂ l₂) fun (ok2, ()) =>
       .let_ (op2 (.and .bool) (.var ok1) (.var ok2)) fun (ok, ()) =>
       .jnz (.var ok)
         (.let_ (op2 (.mul qi64) lo₂ (.imm (BitVec.ofNat 64 elemTy.stride))) fun (off, ()) =>
          .let_ (op2 (.add qi64) d₂ (.var off)) fun (d', ()) =>
          .let_ (op2 (.sub qi64) hi₂ lo₂) fun (l', ()) =>
          .let_ (op2 (.sub qi64) c₂ lo₂) fun (c', ()) =>
            k₂ (.var d', .var l', .var c', ()))
         (emitAbort .sliceOob)) :=
  .let_ (.mk _ (.cons hlo (.cons hhi .nil))) fun _ _ =>
  .let_ (.mk _ (.cons (hhi.weaken (fun _ q => List.mem_cons_of_mem _ q))
      (.cons (hl.weaken (fun _ q => List.mem_cons_of_mem _ q)) .nil))) fun _ _ =>
  .let_ (.mk _ (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
      (.cons (.var List.mem_cons_self) .nil))) fun _ _ =>
  .jnz (.var List.mem_cons_self)
    (.let_ (.mk _ (.cons (hlo.weaken (fun _ q => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))))
        (.cons (ArgRel.imm (t := qi64) _) .nil))) fun _ _ =>
     .let_ (.mk _ (.cons (hd.weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))
        (.cons (.var List.mem_cons_self) .nil))) fun _ _ =>
     .let_ (.mk _ (.cons (hhi.weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))))))
        (.cons (hlo.weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))) .nil)))
        fun _ _ =>
     .let_ (.mk _ (.cons (hc.weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))))
        (.cons (hlo.weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))))))) .nil))) fun _ _ =>
      hk (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))))
        (fun _ q => q)
        (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
            (.cons (.var List.mem_cons_self) .nil))))
    (emitAbort_wf .sliceOob)

private theorem unwindT_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} :
    ∀ {n : Nat}
      {ds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
      {ds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)},
      ListRel (DeferWf G D) ds₁ ds₂ →
      ∀ {e₁ : QExpr V₁ L₁ rs} {e₂ : QExpr V₂ L₂ rs},
        LeanQbe.T.Wf G D e₁ e₂ →
        LeanQbe.T.Wf G D (unwindT n ds₁ e₁) (unwindT n ds₂ e₂)
  | 0, _, _, _, _, _, he => he
  | _ + 1, [], [], .nil, _, _, he => he
  | _ + 1, _ :: _, _ :: _, .cons hd hds, _, _, he =>
      hd (fun _ hp => hp) (fun _ hp => hp) (unwindT_wf hds he)

private theorem unwindIfNeverT_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (r : HareTy)
    {ds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {ds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    (hds : ListRel (DeferWf G D) ds₁ ds₂)
    {e₁ : QExpr V₁ L₁ rs} {e₂ : QExpr V₂ L₂ rs}
    (he : LeanQbe.T.Wf G D e₁ e₂) :
    LeanQbe.T.Wf G D (unwindIfNeverT r ds₁ e₁) (unwindIfNeverT r ds₂ e₂) := by
  cases r with
  | never =>
      dsimp only [unwindIfNeverT]
      rw [hds.length_eq]
      exact unwindT_wf hds he
  | _ => exact he

/-! ## 4. Main Structural `Wf` Theorem for `compileExpr` -/

mutual
  theorem compileExpr_wf :
      {retTy t : HareTy} →
      {Gv : VarCtx (HVar V₁) (HVar V₂)} →
      {Gl : LblCtx (HLabel L₁) (HLabel L₂)} →
      {Gf : FnCtx HFn HFn} →
      {e₁ : Expr (HVar V₁) (HLabel L₁) HFn retTy t} →
      {e₂ : Expr (HVar V₂) (HLabel L₂) HFn retTy t} →
      Expr.Wf Gv Gl Gf e₁ e₂ →
      ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
        {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
        {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs}
        {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs}
        {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
        (∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2) →
        (∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D) →
        (∀ p ∈ Gf, p.2.1 = p.2.2) →
        ListRel (DeferWf G D) cds₁ cds₂ →
        ContWf G D t k₁ k₂ →
        ContWf G D retTy retK₁ retK₂ →
        LeanQbe.T.Wf G D (compileExpr cds₁ k₁ retK₁ e₁) (compileExpr cds₂ k₂ retK₂ e₂)
    | _, _, _, _, _, _, _, .var hm => fun hGv _ _ _ hk _ =>
        hk (fun _ hp => hp) (fun _ hp => hp) (hGv _ hm)
    | _, _, _, _, _, _, _, .const v => fun _ _ _ _ hk _ =>
        hk (fun _ hp => hp) (fun _ hp => hp) (trel_constArgs _ v)
    | _, _, _, _, _, _, _, .unop op he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG hD hx => emitUnOp_wf op hx (hk.weaken hG hD)) hret
    | _, _, _, _, _, _, _, .binop op h1 h2 => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf h1 hGv hGl hGf hcds
          (fun hG1 hD1 hx =>
            compileExpr_wf h2
              (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
              (fun p hp => ⟨(hGl p hp).1, hD1 _ (hGl p hp).2⟩)
              hGf (deferWfList_weaken hcds hG1 hD1)
              (fun hG2 hD2 hy =>
                emitBinOp_wf op (TRel.argRel_weaken hG2 hx) hy
                  (hk.weaken (fun _ hp => hG2 _ (hG1 _ hp)) (fun _ hp => hD2 _ (hD1 _ hp))))
              (hret.weaken hG1 hD1))
          hret
    | _, _, _, _, _, _, _, .cast op he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG hD hx => emitCastOp_wf op hx (hk.weaken hG hD)) hret
    | _, _, _, _, _, _, _, .isType m he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG hD hx => emitIsType_wf m hx (fun hG2 hD2 hr =>
            hk (fun _ hp => hG2 _ (hG _ hp)) (fun _ hp => hD2 _ (hD _ hp)) hr)) hret
    | _, _, _, _, _, _, _, .isNull he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG hD hx =>
            .let_ (.mk _ (.cons (trel_singleton_inv hx) (.cons (ArgRel.imm (t := qi64) 0#64) .nil)))
              fun _ _ =>
              hk (fun _ hp => List.mem_cons_of_mem _ (hG _ hp)) hD
                (.cons (.var List.mem_cons_self) .nil)) hret
    | _, _, _, _, _, _, _, .mkTuple hes => fun hGv hGl hGf hcds hk hret =>
        compileExprList_wf hes hGv hGl hGf hcds
          (fun hG hD hvs => hk hG hD (trel_joinArgTup hvs)) hret
    | _, _, _, _, _, _, _, .projTuple m he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG hD hx => hk hG hD (trel_projTupleArgs m hx)) hret
    | _, _, _, _, _, _, _, .mkStruct _ _ hes => fun hGv hGl hGf hcds hk hret =>
        compileExprFields_wf hes hGv hGl hGf hcds hk hret
    | _, _, _, _, _, _, _, .projStruct m he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG hD hx => hk hG hD (trel_projStructArgs m hx)) hret
    | _, _, _, _, _, _, _, .mkSlice hd hl hc => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hd hGv hGl hGf hcds (fun hG1 hD1 hx =>
          let hd' := trel_singleton_inv hx
          compileExpr_wf hl
            (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
            (fun p hp => ⟨(hGl p hp).1, hD1 _ (hGl p hp).2⟩)
            hGf (deferWfList_weaken hcds hG1 hD1) (fun hG2 hD2 hy =>
              let hl' := trel_singleton_inv hy
              compileExpr_wf hc
                (fun p hp => TRel.argRel_weaken (fun _ q => hG2 _ (hG1 _ q)) (hGv p hp))
                (fun p hp => ⟨(hGl p hp).1, hD2 _ (hD1 _ (hGl p hp).2)⟩)
                hGf (deferWfList_weaken hcds (fun _ q => hG2 _ (hG1 _ q))
                  (fun _ q => hD2 _ (hD1 _ q)))
                (fun hG3 hD3 hz =>
                  hk (fun _ q => hG3 _ (hG2 _ (hG1 _ q)))
                    (fun _ q => hD3 _ (hD2 _ (hD1 _ q)))
                    (.cons (hd'.weaken (fun _ q => hG3 _ (hG2 _ q)))
                      (.cons (hl'.weaken hG3) (.cons (trel_singleton_inv hz) .nil))))
                (hret.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
            (hret.weaken hG1 hD1)) hret
    | _, _, _, _, _, _, _, .sliceLen he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds (fun hG hD hx =>
          hk hG hD (.cons (trel_triple_inv hx).2.1 .nil)) hret
    | _, _, _, _, _, _, _, .sliceCap he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds (fun hG hD hx =>
          hk hG hD (.cons (trel_triple_inv hx).2.2 .nil)) hret
    | _, _, _, _, _, _, _, .sliceData he => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds (fun hG hD hx =>
          hk hG hD (.cons (trel_triple_inv hx).1 .nil)) hret
    | _, _, _, _, _, _, _, .deref (t := elemTy) hp => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hp hGv hGl hGf hcds (fun hG hD hx =>
          emitLoadHare_wf elemTy (trel_singleton_inv hx) (hk.weaken hG hD)) hret
    | _, _, _, _, _, _, _, .store (t := elemTy) hp hv => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hp hGv hGl hGf hcds (fun hG1 hD1 hx =>
          let ha := trel_singleton_inv hx
          compileExpr_wf hv
            (fun p hp' => TRel.argRel_weaken hG1 (hGv p hp'))
            (fun p hp' => ⟨(hGl p hp').1, hD1 _ (hGl p hp').2⟩)
            hGf (deferWfList_weaken hcds hG1 hD1)
            (fun hG2 hD2 hy =>
              emitStoreHare_wf elemTy (ha.weaken hG2) hy fun hG3 hD3 =>
                hk (fun _ q => hG3 _ (hG2 _ (hG1 _ q))) (fun _ q => hD3 _ (hD2 _ (hD1 _ q))) .nil)
            (hret.weaken hG1 hD1)) hret
    | _, _, _, _, _, _, _, .sliceIndex hs hi => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hs hGv hGl hGf hcds (fun hG1 hD1 hxs =>
          let ⟨hd, hl, _⟩ := trel_triple_inv hxs
          compileExpr_wf hi
            (fun p hp' => TRel.argRel_weaken hG1 (hGv p hp'))
            (fun p hp' => ⟨(hGl p hp').1, hD1 _ (hGl p hp').2⟩)
            hGf (deferWfList_weaken hcds hG1 hD1)
            (fun hG2 hD2 hxi =>
              sliceIndexBody_wf (hd.weaken hG2) (hl.weaken hG2) (trel_singleton_inv hxi)
                (hk.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
            (hret.weaken hG1 hD1)) hret
    | _, _, _, _, _, _, _, .sliceStore hs hi hv => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hs hGv hGl hGf hcds (fun hG1 hD1 hxs =>
          let ⟨hd, hl, _⟩ := trel_triple_inv hxs
          compileExpr_wf hi
            (fun p hp' => TRel.argRel_weaken hG1 (hGv p hp'))
            (fun p hp' => ⟨(hGl p hp').1, hD1 _ (hGl p hp').2⟩)
            hGf (deferWfList_weaken hcds hG1 hD1)
            (fun hG2 hD2 hxi =>
              let hi' := trel_singleton_inv hxi
              .let_ (.mk _ (.cons hi' (.cons (hl.weaken hG2) .nil))) fun _ _ =>
              .jnz (.var List.mem_cons_self)
                (compileExpr_wf hv
                  (fun p hp' => TRel.argRel_weaken
                    (fun _ q => List.mem_cons_of_mem _ (hG2 _ (hG1 _ q))) (hGv p hp'))
                  (fun p hp' => ⟨(hGl p hp').1, hD2 _ (hD1 _ (hGl p hp').2)⟩)
                  hGf
                  (deferWfList_weaken hcds
                    (fun _ q => List.mem_cons_of_mem _ (hG2 _ (hG1 _ q)))
                    (fun _ q => hD2 _ (hD1 _ q)))
                  (fun hG3 hD3 hxv =>
                    sliceStoreWrite_wf
                      (hd.weaken (fun _ q => hG3 _ (List.mem_cons_of_mem _ (hG2 _ q))))
                      (hi'.weaken (fun _ q => hG3 _ (List.mem_cons_of_mem _ q)))
                      hxv
                      (hk.weaken
                        (fun _ q => hG3 _ (List.mem_cons_of_mem _ (hG2 _ (hG1 _ q))))
                        (fun _ q => hD3 _ (hD2 _ (hD1 _ q)))))
                  (hret.weaken
                    (fun _ q => List.mem_cons_of_mem _ (hG2 _ (hG1 _ q)))
                    (fun _ q => hD2 _ (hD1 _ q))))
                (emitAbort_wf .indexOob))
            (hret.weaken hG1 hD1)) hret
    | _, _, _, _, _, _, _, .subslice hs hlo hhi => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hs hGv hGl hGf hcds (fun hG1 hD1 hxs =>
          let ⟨hd, hl, hc⟩ := trel_triple_inv hxs
          compileExpr_wf hlo
            (fun p hp' => TRel.argRel_weaken hG1 (hGv p hp'))
            (fun p hp' => ⟨(hGl p hp').1, hD1 _ (hGl p hp').2⟩)
            hGf (deferWfList_weaken hcds hG1 hD1)
            (fun hG2 hD2 hxlo =>
              let hlo' := trel_singleton_inv hxlo
              compileExpr_wf hhi
                (fun p hp' => TRel.argRel_weaken (fun _ q => hG2 _ (hG1 _ q)) (hGv p hp'))
                (fun p hp' => ⟨(hGl p hp').1, hD2 _ (hD1 _ (hGl p hp').2)⟩)
                hGf (deferWfList_weaken hcds (fun _ q => hG2 _ (hG1 _ q))
                  (fun _ q => hD2 _ (hD1 _ q)))
                (fun hG3 hD3 hxhi =>
                  subsliceBody_wf (hd.weaken (fun _ q => hG3 _ (hG2 _ q)))
                    (hl.weaken (fun _ q => hG3 _ (hG2 _ q)))
                    (hc.weaken (fun _ q => hG3 _ (hG2 _ q)))
                    (hlo'.weaken hG3) (trel_singleton_inv hxhi)
                    (hk.weaken (fun _ q => hG3 _ (hG2 _ (hG1 _ q)))
                      (fun _ q => hD3 _ (hD2 _ (hD1 _ q)))))
                (hret.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
            (hret.weaken hG1 hD1)) hret
    | _, _, _, _, _, _, _, .let_ he hb => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG1 hD1 hx =>
            compileExpr_wf (hb _ _)
              (fun p hp => by
                cases hp with
                | head => exact hx
                | tail _ hp' => exact TRel.argRel_weaken hG1 (hGv p hp'))
              (fun p hp => ⟨(hGl p hp).1, hD1 _ (hGl p hp).2⟩)
              hGf (deferWfList_weaken hcds hG1 hD1) (hk.weaken hG1 hD1) (hret.weaken hG1 hD1))
          hret
    | _, _, _, _, _, _, _, .if_ hc ht he => fun hGv hGl hGf hcds hk hret =>
        withJoin_wf hk fun _ _ =>
          compileExpr_wf hc hGv
            (fun p hp => ⟨(hGl p hp).1, List.mem_cons_of_mem _ (hGl p hp).2⟩)
            hGf (deferWfList_weaken hcds (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
            (fun hG1 hD1 hb =>
              .jnz (trel_singleton_inv hb)
                (compileExpr_wf ht
                  (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
                  (fun p hp => ⟨(hGl p hp).1, hD1 _ (List.mem_cons_of_mem _ (hGl p hp).2)⟩)
                  hGf (deferWfList_weaken hcds hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))
                  (fun _ hD2 hv => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hv)
                  (hret.weaken hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q))))
                (compileExpr_wf he
                  (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
                  (fun p hp => ⟨(hGl p hp).1, hD1 _ (List.mem_cons_of_mem _ (hGl p hp).2)⟩)
                  hGf (deferWfList_weaken hcds hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))
                  (fun _ hD2 hv => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hv)
                  (hret.weaken hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))))
            (hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
    | _, _, _, _, _, _, _, .switch_ hs hcs => fun hGv hGl hGf hcds hk hret =>
        withJoin_wf hk fun _ _ =>
          compileExpr_wf hs hGv
            (fun p hp => ⟨(hGl p hp).1, List.mem_cons_of_mem _ (hGl p hp).2⟩)
            hGf (deferWfList_weaken hcds (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
            (fun hG1 hD1 hv =>
              compileSwitchCases_wf hcs
                (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
                (fun p hp => ⟨(hGl p hp).1, hD1 _ (List.mem_cons_of_mem _ (hGl p hp).2)⟩)
                hGf (deferWfList_weaken hcds hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))
                hv (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
                (hret.weaken hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q))))
            (hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
    | _, _, _, _, _, _, _, .match_ hs has => fun hGv hGl hGf hcds hk hret =>
        withJoin_wf hk fun _ _ =>
          compileExpr_wf hs hGv
            (fun p hp => ⟨(hGl p hp).1, List.mem_cons_of_mem _ (hGl p hp).2⟩)
            hGf (deferWfList_weaken hcds (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
            (fun hG1 hD1 hv =>
              compileMatchArms_wf has
                (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
                (fun p hp => ⟨(hGl p hp).1, hD1 _ (List.mem_cons_of_mem _ (hGl p hp).2)⟩)
                hGf (deferWfList_weaken hcds hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))
                hv (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
                (hret.weaken hG1 (fun _ q => hD1 _ (List.mem_cons_of_mem _ q))))
            (hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
    | _, _, _, _, _, _, _, .matchNull hs hn hp => fun hGv hGl hGf hcds hk hret =>
        withJoin_wf hk fun _ _ =>
          compileExpr_wf hs hGv
            (fun p hp' => ⟨(hGl p hp').1, List.mem_cons_of_mem _ (hGl p hp').2⟩)
            hGf (deferWfList_weaken hcds (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
            (fun hG1 hD1 hv =>
              let ha := trel_singleton_inv hv
              .let_ (.mk _ (.cons ha (.cons (ArgRel.imm (t := qi64) 0#64) .nil))) fun _ _ =>
                .jnz (.var List.mem_cons_self)
                  (compileExpr_wf hn
                    (fun p hp' => TRel.argRel_weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q))
                      (hGv p hp'))
                    (fun p hp' => ⟨(hGl p hp').1, hD1 _ (List.mem_cons_of_mem _ (hGl p hp').2)⟩)
                    hGf (deferWfList_weaken hcds (fun _ q => List.mem_cons_of_mem _ (hG1 _ q))
                      (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))
                    (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
                    (hret.weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q))
                      (fun _ q => hD1 _ (List.mem_cons_of_mem _ q))))
                  (compileExpr_wf (hp _ _)
                    (fun p hp' => by
                      cases hp' with
                      | head => exact .cons (ha.weaken (fun _ q => List.mem_cons_of_mem _ q)) .nil
                      | tail _ hp'' =>
                          exact TRel.argRel_weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q))
                            (hGv p hp''))
                    (fun p hp' => ⟨(hGl p hp').1, hD1 _ (List.mem_cons_of_mem _ (hGl p hp').2)⟩)
                    hGf (deferWfList_weaken hcds (fun _ q => List.mem_cons_of_mem _ (hG1 _ q))
                      (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))
                    (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
                    (hret.weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q))
                      (fun _ q => hD1 _ (List.mem_cons_of_mem _ q)))))
            (hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
    | _, _, _, _, _, _, _, .block hb => fun hGv hGl hGf hcds hk hret =>
        .group
          (fun _ _ =>
            .cons
              (fun xs₁ xs₂ =>
                hk (fun _ q => List.mem_append_right _ q)
                  (fun _ q => List.mem_cons_of_mem _ q)
                  (trel_tupVarsToArgs xs₁ xs₂))
              .nil)
          (fun (j₁, ()) (j₂, ()) =>
            compileExpr_wf (hb ⟨_, j₁⟩ ⟨_, j₂⟩) hGv
              (fun p hp => by
                cases hp with
                | head => exact ⟨hcds.length_eq, List.mem_cons_self⟩
                | tail _ hp' => exact ⟨(hGl p hp').1, List.mem_cons_of_mem _ (hGl p hp').2⟩)
              hGf (deferWfList_weaken hcds (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))
              (fun _ hD hr => .jump (hD _ List.mem_cons_self) hr)
              (hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)))
    | _, _, _, _, _, _, _, .loop hi hb => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hi hGv hGl hGf hcds
          (fun hG1 hD1 hs0 =>
            .group
              (fun (jc₁, jb₁, ()) (jc₂, jb₂, ()) =>
                .cons
                  (fun xs₁ xs₂ =>
                    compileExpr_wf (hb ⟨_, jc₁⟩ ⟨_, jc₂⟩ ⟨_, jb₁⟩ ⟨_, jb₂⟩ _ _)
                      (fun p hp => by
                        cases hp with
                        | head => exact trel_tupVarsToArgs xs₁ xs₂
                        | tail _ hp' =>
                            exact TRel.argRel_weaken
                              (fun _ q => List.mem_append_right _ (hG1 _ q)) (hGv p hp'))
                      (fun p hp => by
                        cases hp with
                        | head => exact ⟨hcds.length_eq, List.mem_cons_self⟩
                        | tail _ hp' =>
                            cases hp' with
                            | head =>
                                exact ⟨hcds.length_eq, List.mem_cons_of_mem _ List.mem_cons_self⟩
                            | tail _ hp'' =>
                                exact ⟨(hGl p hp'').1, List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ (hD1 _ (hGl p hp'').2))⟩)
                      hGf
                      (deferWfList_weaken hcds
                        (fun _ q => List.mem_append_right _ (hG1 _ q))
                        (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD1 _ q))))
                      (fun _ hD2 hs' => .jump (hD2 _ List.mem_cons_self) hs')
                      (hret.weaken
                        (fun _ q => List.mem_append_right _ (hG1 _ q))
                        (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD1 _ q)))))
                  (.cons
                    (fun ys₁ ys₂ =>
                      hk (fun _ q => List.mem_append_right _ (hG1 _ q))
                        (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD1 _ q)))
                        (trel_tupVarsToArgs ys₁ ys₂))
                    .nil))
              (fun _ _ => .jump List.mem_cons_self hs0))
          hret
    | _, _, _, _, _, _, _, .jump hm he => fun hGv hGl hGf hcds _ hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG1 hD1 hv => by
            rw [hcds.length_eq, (hGl _ hm).1]
            exact unwindT_wf (deferWfList_weaken hcds hG1 hD1) (.jump (hD1 _ (hGl _ hm).2) hv))
          hret
    | _, _, _, _, _, _, _, .ret he => fun hGv hGl hGf hcds _ hret =>
        compileExpr_wf he hGv hGl hGf hcds
          (fun hG1 hD1 hrv => by
            rw [hcds.length_eq]
            exact unwindT_wf (deferWfList_weaken hcds hG1 hD1) (hret hG1 hD1 hrv))
          hret
    | _, _, _, _, _, _, _, .abort r => fun _ _ _ _ _ _ => emitAbort_wf r
    | _, _, _, _, _, _, _, .absurd he => fun hGv hGl hGf hcds _ hret =>
        compileExpr_wf he hGv hGl hGf hcds (fun _ _ _ => .hlt) hret
    | _, _, _, _, _, _, _, .defer_ _ _ hc hb => fun hGv hGl hGf hcds hk hret =>
        have hdwf : DeferWf _ _
            (fun next => withJoinUnit next fun jAfter =>
              compileExpr [] (fun _ => jAfter) (fun _ => .hlt) _)
            (fun next => withJoinUnit next fun jAfter =>
              compileExpr [] (fun _ => jAfter) (fun _ => .hlt) _) := by
          intro G' D' e₁ e₂ hG' hD' he
          exact withJoinUnit_wf he fun _ _ =>
            compileExpr_wf hc
              (fun p hp => TRel.argRel_weaken hG' (hGv p hp))
              (fun _ hp => nomatch hp) hGf .nil
              (fun _ hD'' _ => .jump (hD'' _ List.mem_cons_self) .nil)
              (fun _ _ _ => .hlt)
        compileExpr_wf hb hGv hGl hGf (.cons hdwf hcds)
          (fun hG' hD' hv => hdwf hG' hD' (hk hG' hD' hv)) hret
    | _, r, _, _, _, _, _, .call hm hes => fun hGv hGl hGf hcds hk hret =>
        compileExprList_wf hes hGv hGl hGf hcds
          (fun hG1 hD1 hargs => by
            have hf := hGf _ hm
            dsimp only at hf
            rw [hf]
            exact unwindIfNeverT_wf r (deferWfList_weaken hcds hG1 hD1)
              (.call _ (trel_joinArgTup hargs) fun xs₁ xs₂ =>
                hk (fun _ q => List.mem_append_right _ (hG1 _ q)) hD1
                  (trel_tupVarsToArgs xs₁ xs₂)))
          hret

  private theorem compileExprList_wf :
      {retTy : HareTy} → {ts : List HareTy} →
      {Gv : VarCtx (HVar V₁) (HVar V₂)} →
      {Gl : LblCtx (HLabel L₁) (HLabel L₂)} →
      {Gf : FnCtx HFn HFn} →
      {es₁ : ExprList (HVar V₁) (HLabel L₁) HFn retTy ts} →
      {es₂ : ExprList (HVar V₂) (HLabel L₂) HFn retTy ts} →
      ExprList.Wf Gv Gl Gf es₁ es₂ →
      ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
        {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
        {k₁ : Tup (HVar V₁) ts → QExpr V₁ L₁ rs}
        {k₂ : Tup (HVar V₂) ts → QExpr V₂ L₂ rs}
        {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs}
        {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
        (∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2) →
        (∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D) →
        (∀ p ∈ Gf, p.2.1 = p.2.2) →
        ListRel (DeferWf G D) cds₁ cds₂ →
        (∀ {G' D' xs₁ xs₂}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
          TRel (fun _ a b => TRel (ArgRel G') a b) xs₁ xs₂ →
          LeanQbe.T.Wf G' D' (k₁ xs₁) (k₂ xs₂)) →
        ContWf G D retTy retK₁ retK₂ →
        LeanQbe.T.Wf G D (compileExprList cds₁ k₁ retK₁ es₁) (compileExprList cds₂ k₂ retK₂ es₂)
    | _, _, _, _, _, _, _, .nil => fun _ _ _ _ hk _ => hk (fun _ q => q) (fun _ q => q) .nil
    | _, _, _, _, _, _, _, .cons hh ht => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hh hGv hGl hGf hcds
          (fun hG1 hD1 hv =>
            compileExprList_wf ht
              (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
              (fun p hp => ⟨(hGl p hp).1, hD1 _ (hGl p hp).2⟩)
              hGf (deferWfList_weaken hcds hG1 hD1)
              (fun hG2 hD2 hvs =>
                hk (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))
                  (.cons (TRel.argRel_weaken hG2 hv) hvs))
              (hret.weaken hG1 hD1))
          hret

  private theorem compileExprFields_wf :
      {retTy : HareTy} → {fs : StructFields} →
      {Gv : VarCtx (HVar V₁) (HVar V₂)} →
      {Gl : LblCtx (HLabel L₁) (HLabel L₂)} →
      {Gf : FnCtx HFn HFn} →
      {es₁ : ExprFields (HVar V₁) (HLabel L₁) HFn retTy fs} →
      {es₂ : ExprFields (HVar V₂) (HLabel L₂) HFn retTy fs} →
      ExprFields.Wf Gv Gl Gf es₁ es₂ →
      ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
        {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
        {k₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs) → QExpr V₁ L₁ rs}
        {k₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs) → QExpr V₂ L₂ rs}
        {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs}
        {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
        (∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2) →
        (∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D) →
        (∀ p ∈ Gf, p.2.1 = p.2.2) →
        ListRel (DeferWf G D) cds₁ cds₂ →
        ContWf G D (.struct "" false fs) k₁ k₂ →
        ContWf G D retTy retK₁ retK₂ →
        LeanQbe.T.Wf G D (compileExprFields cds₁ k₁ retK₁ es₁)
          (compileExprFields cds₂ k₂ retK₂ es₂)
    | _, _, _, _, _, _, _, .nil => fun _ _ _ _ hk _ => hk (fun _ q => q) (fun _ q => q) .nil
    | _, _, _, _, _, _, _, .cons hh ht => fun hGv hGl hGf hcds hk hret =>
        compileExpr_wf hh hGv hGl hGf hcds
          (fun hG1 hD1 hv =>
            compileExprFields_wf ht
              (fun p hp => TRel.argRel_weaken hG1 (hGv p hp))
              (fun p hp => ⟨(hGl p hp).1, hD1 _ (hGl p hp).2⟩)
              hGf (deferWfList_weaken hcds hG1 hD1)
              (fun hG2 hD2 hvs =>
                hk (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))
                  (trel_tupAppend (TRel.argRel_weaken hG2 hv) hvs))
              (hret.weaken hG1 hD1))
          hret

  private theorem compileMatchArms_wf :
      {retTy resTy : HareTy} → {ts : List HareTy} →
      {Gv : VarCtx (HVar V₁) (HVar V₂)} →
      {Gl : LblCtx (HLabel L₁) (HLabel L₂)} →
      {Gf : FnCtx HFn HFn} →
      {as₁ : MatchArms (HVar V₁) (HLabel L₁) HFn retTy resTy ts} →
      {as₂ : MatchArms (HVar V₂) (HLabel L₂) HFn retTy resTy ts} →
      MatchArms.Wf Gv Gl Gf as₁ as₂ →
      ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
        {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
        {v₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ts)}
        {v₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ts)}
        {k₁ : HVar V₁ resTy → QExpr V₁ L₁ rs} {k₂ : HVar V₂ resTy → QExpr V₂ L₂ rs}
        {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs}
        {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
        (∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2) →
        (∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D) →
        (∀ p ∈ Gf, p.2.1 = p.2.2) →
        ListRel (DeferWf G D) cds₁ cds₂ →
        TRel (ArgRel G) v₁ v₂ →
        ContWf G D resTy k₁ k₂ →
        ContWf G D retTy retK₁ retK₂ →
        LeanQbe.T.Wf G D (compileMatchArms cds₁ k₁ retK₁ v₁ as₁)
          (compileMatchArms cds₂ k₂ retK₂ v₂ as₂)
    | _, _, [], _, _, _, _, _, .nil => fun _ _ _ _ _ _ _ => .hlt
    | _, _, [_], _, _, _, _, _, .cons ha .nil => fun hGv hGl hGf hcds hv hk hret =>
        compileExpr_wf (ha _ _)
          (fun p hp => by
            cases hp with
            | head => exact hv
            | tail _ hp' => exact hGv p hp')
          hGl hGf hcds hk hret
    | _, _, hd :: u :: ms, _, _, _, _, _, .cons ha hr => fun hGv hGl hGf hcds hv hk hret => by
        cases hv with
        | cons ht hrest =>
            let ⟨h1, h2⟩ :=
              trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hrest
            exact .jnz ht
              (compileExpr_wf (ha _ _)
                (fun p hp => by
                  cases hp with
                  | head => exact h1
                  | tail _ hp' => exact hGv p hp')
                hGl hGf hcds hk hret)
              (compileMatchArms_wf hr hGv hGl hGf hcds h2 hk hret)

  private theorem compileSwitchCases_wf :
      {retTy scrutTy resTy : HareTy} →
      {Gv : VarCtx (HVar V₁) (HVar V₂)} →
      {Gl : LblCtx (HLabel L₁) (HLabel L₂)} →
      {Gf : FnCtx HFn HFn} →
      {cs₁ : SwitchCases (HVar V₁) (HLabel L₁) HFn retTy scrutTy resTy} →
      {cs₂ : SwitchCases (HVar V₂) (HLabel L₂) HFn retTy scrutTy resTy} →
      SwitchCases.Wf Gv Gl Gf cs₁ cs₂ →
      ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
        {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
        {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
        {v₁ : HVar V₁ scrutTy} {v₂ : HVar V₂ scrutTy}
        {k₁ : HVar V₁ resTy → QExpr V₁ L₁ rs} {k₂ : HVar V₂ resTy → QExpr V₂ L₂ rs}
        {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs}
        {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
        (∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2) →
        (∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D) →
        (∀ p ∈ Gf, p.2.1 = p.2.2) →
        ListRel (DeferWf G D) cds₁ cds₂ →
        TRel (ArgRel G) v₁ v₂ →
        ContWf G D resTy k₁ k₂ →
        ContWf G D retTy retK₁ retK₂ →
        LeanQbe.T.Wf G D (compileSwitchCases cds₁ k₁ retK₁ v₁ cs₁)
          (compileSwitchCases cds₂ k₂ retK₂ v₂ cs₂)
    | _, _, _, _, _, _, _, _, .default hb => fun hGv hGl hGf hcds _ hk hret =>
        compileExpr_wf hb hGv hGl hGf hcds hk hret
    | _, scrutTy, _, _, _, _, _, _, .case pat hb hr => fun hGv hGl hGf hcds hv hk hret =>
        withJoinBool2_wf
          (compileExpr_wf hb hGv hGl hGf hcds hk hret)
          (compileSwitchCases_wf hr hGv hGl hGf hcds hv hk hret)
          fun _ _ _ _ =>
            emitEqBranch_wf scrutTy pat hv
              (fun _ => .jump List.mem_cons_self .nil)
              (fun _ => .jump (List.mem_cons_of_mem _ List.mem_cons_self) .nil)
end

theorem compileFuncBody_wf {r : HareTy}
    {Gv : VarCtx (HVar V₁) (HVar V₂)} {Gf : FnCtx HFn HFn}
    {e₁ : Expr (HVar V₁) (HLabel L₁) HFn r r} {e₂ : Expr (HVar V₂) (HLabel L₂) HFn r r}
    (he : Expr.Wf Gv ([] : LblCtx (HLabel L₁) (HLabel L₂)) Gf e₁ e₂)
    {G : Ctx V₁ V₂}
    (hGv : ∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2)
    (hGf : ∀ p ∈ Gf, p.2.1 = p.2.2) :
    LeanQbe.T.Wf G ([] : Ctx L₁ L₂) (compileFuncBody e₁) (compileFuncBody e₂) :=
  compileExpr_wf he hGv (fun _ hp => nomatch hp) hGf .nil
    (fun _ _ hv => .ret hv) (fun _ _ hv => .ret hv)

end ArgRelLemmas

/-! ## 5. Function & Module `Wf` Theorems -/

/-- Every well-formed Hare `Func` compiles to a well-formed `LeanQbe.T.Func`. -/
theorem Func.toFunc_wf {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf) :
    LeanQbe.T.Func.Wf f.toFunc := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have hargs := trel_splitArgTup as (trel_tupVarsToArgs (G := []) xs₁ xs₂)
  rw [List.append_nil] at hargs
  exact compileFuncBody_wf
    (hwf (HVar V₁) (HVar V₂) (HLabel L₁) (HLabel L₂) HFn HFn _ _)
    (trel_zip_all hargs) (fun _ hp => nomatch hp)

/-- Every well-formed Hare `Func` compiles to a well-formed `LeanQbe.T.Fn`. -/
theorem Func.toFn_wf {as : List HareTy} {r : HareTy} {f : Func as r} (name : Sym) (hwf : f.Wf) :
    (f.toFn name).Wf :=
  Func.toFunc_wf hwf

private theorem zip_self_eq {α : Type} {f : α → Type} :
    ∀ {xs : List α} (v : Tup f xs), ∀ p ∈ Tup.zip v v, p.2.1 = p.2.2
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, vs), p, hp => by
      cases hp with
      | head => rfl
      | tail _ hp' => exact zip_self_eq vs p hp'

private theorem fnBodies_fnBody_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} :
    ∀ {sigs : List FnSig} {Gf : FnCtx HFn HFn}
      {bs₁ : FnBodies (HVar V₁) (HLabel L₁) HFn sigs}
      {bs₂ : FnBodies (HVar V₂) (HLabel L₂) HFn sigs},
      FnBodies.Wf Gf bs₁ bs₂ →
      (∀ p ∈ Gf, p.2.1 = p.2.2) →
      ∀ (as : List HareTy) (r : HareTy)
        (xs₁ : Tup V₁ (HareTy.toQbeTysList as)) (xs₂ : Tup V₂ (HareTy.toQbeTysList as))
        (idx : Nat),
        LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
          (FnBodies.fnBody as r xs₁ idx bs₁)
          (FnBodies.fnBody as r xs₂ idx bs₂)
  | [], _, _, _, .nil, _, _, _, _, _, _ => .hlt
  | (_, _) :: _, _, _, _, .cons hb _, hGf, as, r, xs₁, xs₂, 0 => by
      dsimp only [FnBodies.fnBody]
      split
      · next h =>
          rcases h with ⟨rfl, rfl⟩
          have hargs := trel_splitArgTup _ (trel_tupVarsToArgs (G := []) xs₁ xs₂)
          rw [List.append_nil] at hargs
          exact compileFuncBody_wf (hb _ _) (trel_zip_all hargs) hGf
      · exact .hlt
  | (_, _) :: _, _, _, _, .cons _ hrest, hGf, as, r, xs₁, xs₂, idx + 1 =>
      fnBodies_fnBody_wf hrest hGf as r xs₁ xs₂ idx

private theorem module_fnBody_wf {exports : List FnSig}
    {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} :
    ∀ {Gf : FnCtx HFn HFn}
      {m₁ : Module (HVar V₁) (HLabel L₁) HFn exports}
      {m₂ : Module (HVar V₂) (HLabel L₂) HFn exports},
      Module.Wf Gf m₁ m₂ →
      (∀ p ∈ Gf, p.2.1 = p.2.2) →
      ∀ (as : List HareTy) (r : HareTy)
        (xs₁ : Tup V₁ (HareTy.toQbeTysList as)) (xs₂ : Tup V₂ (HareTy.toQbeTysList as))
        (i j : Nat) (seen : List Sym),
        LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
          (Module.fnBody as r xs₁ i j seen m₁)
          (Module.fnBody as r xs₂ i j seen m₂)
  | _, _, _, .export_ _, _, _, _, _, _, _, _, _ => .hlt
  | _, _, _, .letFn _ hb hk, hGf, as, r, xs₁, xs₂, i, j, seen => by
      dsimp only [Module.fnBody]
      split
      · split
        · next h =>
            rcases h with ⟨rfl, rfl⟩
            have hargs := trel_splitArgTup _ (trel_tupVarsToArgs (G := []) xs₁ xs₂)
            rw [List.append_nil] at hargs
            exact compileFuncBody_wf (hb _ _) (trel_zip_all hargs) hGf
        · exact .hlt
      · exact module_fnBody_wf (hk _ _)
          (fun p hp => by cases hp with | head => rfl | tail _ hp' => exact hGf p hp')
          as r xs₁ xs₂ i (j + 1) _
  | _, _, _, .letMutRec names hbs hk, hGf, as, r, xs₁, xs₂, i, j, seen => by
      dsimp only [Module.fnBody]
      let syms := (allocGroupSyms seen names).1
      have hGf' : ∀ p ∈ (Tup.zip syms syms ++ _), p.2.1 = p.2.2 := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact zip_self_eq syms p h1
        · exact hGf p h2
      split
      · exact fnBodies_fnBody_wf (hbs syms syms) hGf' as r xs₁ xs₂ _
      · exact module_fnBody_wf (hk syms syms) hGf' as r xs₁ xs₂ i _ _

/-- Every compiled function in `M.toT` is well-formed (`LeanQbe.T.Fn.Wf`). -/
theorem ClosedModule.toT_fns_wf {exports : List FnSig} {M : ClosedModule exports} (hwf : M.Wf) :
    ∀ fn ∈ M.toT.fns, fn.Wf := by
  intro fn hfn
  simp only [ClosedModule.toT, List.mem_map] at hfn
  obtain ⟨⟨⟨sym, as, r⟩, i⟩, _, rfl⟩ := hfn
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  exact module_fnBody_wf
    (hwf (HVar V₁) (HVar V₂) (HLabel L₁) (HLabel L₂) HFn HFn)
    (fun _ hp => nomatch hp) as r xs₁ xs₂ i 0 [hareAbortSym]

end

end LeanQbe.T.Frontend.Hare
