/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Compile
public import LeanQbe.T.Frontend.Hare.Wf
public import LeanQbe.T.Frontend.PhoasKit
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

open LeanQbe.T (Ty Arg Tup TRel Member Sym Ctx ArgRel OpCode)
open PhoasKit (argRel_mono argRel_castBits letOp1 letOp2 letOp1Arg letOp2Arg letOp1_wf letOp2_wf)

/-! ## 1. Hoisted Kripke `Wf` Predicates (`ContWf`, `DeferWf`) -/

public section

/-- Kripke-monotone relational `Wf` invariant on compiled CPS continuations. -/
def ContWf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (t : HareTy)
    (k₁ : HVar V₁ t → QExpr V₁ L₁ rs) (k₂ : HVar V₂ t → QExpr V₂ L₂ rs) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {x₁ : HVar V₁ t} {x₂ : HVar V₂ t},
    (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    TRel (ArgRel G') x₁ x₂ → LeanQbe.T.Wf G' D' (k₁ x₁) (k₂ x₂)

/-- Kripke-monotone relational `Wf` invariant on compiled `defer` cleanup transformers. -/
private def DeferWf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂)
    (d₁ : QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)
    (d₂ : QExpr V₂ L₂ rs → QExpr V₂ L₂ rs) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {e₁ : QExpr V₁ L₁ rs} {e₂ : QExpr V₂ L₂ rs},
    (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    LeanQbe.T.Wf G' D' e₁ e₂ → LeanQbe.T.Wf G' D' (d₁ e₁) (d₂ e₂)

/-! ## 2. `ArgRel`, `Tup`, and Context Structural Lemmas -/

section ArgRelLemmas
variable {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}

private abbrev ArgContWf (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (t : Ty)
    (k₁ : Arg V₁ t → QExpr V₁ L₁ rs) (k₂ : Arg V₂ t → QExpr V₂ L₂ rs) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {a₁ : Arg V₁ t} {a₂ : Arg V₂ t},
    (∀ p ∈ G, p ∈ G') → ArgRel G' t a₁ a₂ → LeanQbe.T.Wf G' D (k₁ a₁) (k₂ a₂)

private abbrev TupListContWf (G : Ctx V₁ V₂) (D : Ctx L₁ L₂) (ts : List HareTy)
    (k₁ : Tup (HVar V₁) ts → QExpr V₁ L₁ rs) (k₂ : Tup (HVar V₂) ts → QExpr V₂ L₂ rs) : Prop :=
  ∀ {G' : Ctx V₁ V₂} {D' : Ctx L₁ L₂} {xs₁ : Tup (HVar V₁) ts} {xs₂ : Tup (HVar V₂) ts},
    (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
    TRel (fun _ a b => TRel (ArgRel G') a b) xs₁ xs₂ → LeanQbe.T.Wf G' D' (k₁ xs₁) (k₂ xs₂)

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

/-- Bundled Kripke context invariant across compiled expressions. -/
private def CompileCtxWf (Gv : VarCtx (HVar V₁) (HVar V₂))
    (Gl : LblCtx (HLabel L₁) (HLabel L₂)) (Gf : FnCtx HFn HFn)
    (G : Ctx V₁ V₂) (D : Ctx L₁ L₂)
    (cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs))
    (cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)) : Prop :=
  (∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2) ∧
  (∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D) ∧
  (∀ p ∈ Gf, p.2.1 = p.2.2) ∧
  ListRel (DeferWf G D) cds₁ cds₂

private theorem CompileCtxWf.weaken {Gv : VarCtx (HVar V₁) (HVar V₂)}
    {Gl : LblCtx (HLabel L₁) (HLabel L₂)} {Gf : FnCtx HFn HFn}
    {G G' : Ctx V₁ V₂} {D D' : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    (hc : CompileCtxWf Gv Gl Gf G D cds₁ cds₂)
    (hG : ∀ p ∈ G, p ∈ G') (hD : ∀ p ∈ D, p ∈ D') :
    CompileCtxWf Gv Gl Gf G' D' cds₁ cds₂ :=
  ⟨fun p hp => TRel.argRel_weaken hG (hc.1 p hp),
   fun p hp => ⟨(hc.2.1 p hp).1, hD _ (hc.2.1 p hp).2⟩,
   hc.2.2.1,
   deferWfList_weaken hc.2.2.2 hG hD⟩

private theorem CompileCtxWf.pushVar {Gv : VarCtx (HVar V₁) (HVar V₂)}
    {Gl : LblCtx (HLabel L₁) (HLabel L₂)} {Gf : FnCtx HFn HFn}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    (hc : CompileCtxWf Gv Gl Gf G D cds₁ cds₂)
    {t : HareTy} {x₁ : HVar V₁ t} {x₂ : HVar V₂ t} (hx : TRel (ArgRel G) x₁ x₂) :
    CompileCtxWf (⟨t, x₁, x₂⟩ :: Gv) Gl Gf G D cds₁ cds₂ :=
  ⟨fun p hp => by
     cases hp with
     | head => exact hx
     | tail _ hp' => exact hc.1 p hp',
   hc.2.1, hc.2.2.1, hc.2.2.2⟩

private theorem CompileCtxWf.pushLbl {Gv : VarCtx (HVar V₁) (HVar V₂)}
    {Gl : LblCtx (HLabel L₁) (HLabel L₂)} {Gf : FnCtx HFn HFn}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    (hc : CompileCtxWf Gv Gl Gf G D cds₁ cds₂)
    {t : HareTy} (j₁ : L₁ t.toQbeTys) (j₂ : L₂ t.toQbeTys) :
    CompileCtxWf Gv (⟨t, ⟨cds₁.length, j₁⟩, ⟨cds₂.length, j₂⟩⟩ :: Gl) Gf
      G (⟨t.toQbeTys, j₁, j₂⟩ :: D) cds₁ cds₂ :=
  ⟨hc.1,
   fun p hp => by
     cases hp with
     | head => exact ⟨hc.2.2.2.length_eq, List.mem_cons_self⟩
     | tail _ hp' => exact ⟨(hc.2.1 p hp').1, List.mem_cons_of_mem _ (hc.2.1 p hp').2⟩,
   hc.2.2.1,
   deferWfList_weaken hc.2.2.2 (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)⟩

private theorem trel_tupAppend {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {as bs : List α} {x₁ : Tup f as} {x₂ : Tup g as} {y₁ : Tup f bs} {y₂ : Tup g bs}
    (hx : TRel R x₁ x₂) (hy : TRel R y₁ y₂) :
    TRel R (tupAppend x₁ y₁) (tupAppend x₂ y₂) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => exact .cons h ih

private theorem trel_tupSplit {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {as bs : List α} {z₁ : Tup f (as ++ bs)} {z₂ : Tup g (as ++ bs)}
    (hz : TRel R z₁ z₂) :
    TRel R (tupSplit (as := as) (bs := bs) z₁).1 (tupSplit (as := as) (bs := bs) z₂).1 ∧
    TRel R (tupSplit (as := as) (bs := bs) z₁).2 (tupSplit (as := as) (bs := bs) z₂).2 := by
  induction as with
  | nil => exact ⟨.nil, hz⟩
  | cons _ _ ih =>
      rcases z₁ with ⟨_, r₁⟩
      rcases z₂ with ⟨_, r₂⟩
      cases hz with
      | cons hx hr =>
          have ⟨h1, h2⟩ := ih hr
          exact ⟨.cons hx h1, h2⟩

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

private theorem trel_joinArgTup {G : Ctx V₁ V₂}
    {as : List HareTy} {xs₁ : Tup (HVar V₁) as} {xs₂ : Tup (HVar V₂) as}
    (h : TRel (fun _ a b => TRel (ArgRel G) a b) xs₁ xs₂) :
    TRel (ArgRel G) (joinArgTup xs₁) (joinArgTup xs₂) := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact trel_tupAppend hx ih

private theorem trel_splitArgTup {G : Ctx V₁ V₂} :
    ∀ (as : List HareTy) {xs₁ : Tup (Arg V₁) (HareTy.toQbeTysList as)}
      {xs₂ : Tup (Arg V₂) (HareTy.toQbeTysList as)},
      TRel (ArgRel G) xs₁ xs₂ →
      TRel (fun _ a b => TRel (ArgRel G) a b) (splitArgTup as xs₁) (splitArgTup as xs₂)
  | [], (), (), _ => .nil
  | hd :: tl, _, _, h =>
      let ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) h
      .cons h1 (trel_splitArgTup tl h2)

private theorem trel_projTupleArgs {G : Ctx V₁ V₂} :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      {xs₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts)}
      {xs₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts)},
      TRel (ArgRel G) xs₁ xs₂ →
      TRel (ArgRel G) (projTupleArgs m xs₁) (projTupleArgs m xs₂) := by
  intro ts
  induction ts with
  | nil => intro _ m; nomatch m
  | cons hd tl ih =>
      intro _ m _ _ h
      cases m with
      | here => exact (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) h).1
      | there m' =>
          exact ih m' (trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) h).2

private theorem trel_projStructArgs {G : Ctx V₁ V₂} :
    ∀ {fs : StructFields} {nm : String} {t : HareTy} (m : Member (nm, t) fs)
      {xs₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs)}
      {xs₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs)},
      TRel (ArgRel G) xs₁ xs₂ →
      TRel (ArgRel G) (projStructArgs m xs₁) (projStructArgs m xs₂) := by
  intro fs
  induction fs with
  | nil => intro _ _ m; nomatch m
  | cons f tl ih =>
      intro _ t m _ _ h
      cases m with
      | here => exact (trel_tupSplit (as := t.toQbeTys) (bs := HareTy.toQbeTysFields tl) h).1
      | there m' =>
          exact ih m' (trel_tupSplit (as := f.2.toQbeTys) (bs := HareTy.toQbeTysFields tl) h).2

private theorem trel_injectTaggedArgs {G : Ctx V₁ V₂}
    {ts : List HareTy} {t : HareTy} (m : Member t ts)
    {x₁ : HVar V₁ t} {x₂ : HVar V₂ t} (hx : TRel (ArgRel G) x₁ x₂) :
    TRel (ArgRel G) (injectTaggedArgs m x₁) (injectTaggedArgs m x₂) := by
  induction ts with
  | nil => nomatch m
  | cons hd tl ih =>
      cases tl with
      | nil =>
          cases m with
          | here => exact hx
          | there m' => nomatch m'
      | cons u ms =>
          cases m with
          | here =>
              exact .cons (ArgRel.imm (t := .bool) true) (trel_tupAppend hx (trel_defaultArgs _))
          | there m' =>
              exact .cons (ArgRel.imm (t := .bool) false)
                (trel_tupAppend (trel_defaultArgs _) (ih m'))

private theorem trel_singleton_inv {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a : α} {x : Tup f [a]} {y : Tup g [a]} (h : TRel R x y) : R a x.1 y.1 := by
  cases h with | cons hx _ => exact hx

private theorem trel_pair_inv {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a : α} {as : List α} {x : Tup f (a :: as)} {y : Tup g (a :: as)} (h : TRel R x y) :
    R a x.1 y.1 ∧ TRel R x.2 y.2 := by
  cases h with | cons hx hr => exact ⟨hx, hr⟩

private theorem trel_triple_inv {α : Type} {f g : α → Type} {R : ∀ a, f a → g a → Prop}
    {a b c : α} {x : Tup f [a, b, c]} {y : Tup g [a, b, c]} (h : TRel R x y) :
    R a x.1 y.1 ∧ R b x.2.1 y.2.1 ∧ R c x.2.2.1 y.2.2.1 :=
  let ⟨h1, hr1⟩ := trel_pair_inv h
  let ⟨h2, hr2⟩ := trel_pair_inv hr1
  ⟨h1, h2, trel_singleton_inv hr2⟩

/-! ## 3. Helper Emitter `Wf` Proofs (Zero-`mutual`, Split-Free) -/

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
    (hk : ArgContWf G D qi64 k₁ k₂) :
    LeanQbe.T.Wf G D (emitAddOff b₁ off k₁) (emitAddOff b₂ off k₂) := by
  dsimp only [emitAddOff]
  by_cases h : (off == 0) = true
  · rw [ite_eq_left h, ite_eq_left h]
    exact hk (fun _ hp => hp) hb
  · rw [ite_eq_right h, ite_eq_right h]
    exact letOp2_wf (.add qi64) hb (.imm _) fun _ _ =>
      hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)

private theorem emitIntWidthCast_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (signed : Bool) (m n : Nat)
    {x₁ : Arg V₁ (.bits m)} {x₂ : Arg V₂ (.bits m)} (hx : ArgRel G (.bits m) x₁ x₂)
    {k₁ : Arg V₁ (.bits n) → QExpr V₁ L₁ rs} {k₂ : Arg V₂ (.bits n) → QExpr V₂ L₂ rs}
    (hk : ArgContWf G D (.bits n) k₁ k₂) :
    LeanQbe.T.Wf G D (emitIntWidthCast signed m n x₁ k₁) (emitIntWidthCast signed m n x₂ k₂) := by
  dsimp only [emitIntWidthCast]
  by_cases h : m = n
  · rw [dite_eq_left h, dite_eq_left h]
    exact hk (fun _ hp => hp) (argRel_castBits h hx)
  · rw [dite_eq_right h, dite_eq_right h]
    by_cases hlt : m < n
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      exact letOp1_wf _ hx fun _ _ =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      exact letOp1_wf _ hx fun _ _ =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)

private theorem emitShiftRaw_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (isLeft : Bool) (lt : IntTy)
    {a₁ : Arg V₁ lt.toQbeTy} {a₂ : Arg V₂ lt.toQbeTy}
    {c₁ : Arg V₁ lt.toQbeTy} {c₂ : Arg V₂ lt.toQbeTy}
    (ha : ArgRel G lt.toQbeTy a₁ a₂) (hc : ArgRel G lt.toQbeTy c₁ c₂)
    {k₁ : Arg V₁ lt.toQbeTy → QExpr V₁ L₁ rs} {k₂ : Arg V₂ lt.toQbeTy → QExpr V₂ L₂ rs}
    (hk : ArgContWf G D lt.toQbeTy k₁ k₂) :
    LeanQbe.T.Wf G D (emitShiftRaw isLeft lt a₁ c₁ k₁) (emitShiftRaw isLeft lt a₂ c₂ k₂) :=
  letOp2_wf _ ha hc fun _ _ =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (.var List.mem_cons_self)

private theorem emitShift_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} (isLeft : Bool) (lt rt : IntTy)
    {a₁ : Arg V₁ lt.toQbeTy} {a₂ : Arg V₂ lt.toQbeTy}
    {b₁ : Arg V₁ rt.toQbeTy} {b₂ : Arg V₂ rt.toQbeTy}
    (ha : ArgRel G lt.toQbeTy a₁ a₂) (hb : ArgRel G rt.toQbeTy b₁ b₂)
    {k₁ : Arg V₁ lt.toQbeTy → QExpr V₁ L₁ rs} {k₂ : Arg V₂ lt.toQbeTy → QExpr V₂ L₂ rs}
    (hk : ContWf G D (.int lt) (fun r => k₁ r.1) (fun r => k₂ r.1)) :
    LeanQbe.T.Wf G D (emitShift isLeft lt rt a₁ b₁ k₁) (emitShift isLeft lt rt a₂ b₂ k₂) := by
  dsimp only [emitShift]
  by_cases hs : rt.isSigned = true
  · rw [ite_eq_left hs, ite_eq_left hs]
    refine withJoin_wf hk fun _ _ => ?_
    refine letOp2_wf (.cmp .slt rt.toQbeTy) hb (ArgRel.imm (t := rt.toQbeTy) 0#rt.width)
      fun _ _ => .jnz (.var List.mem_cons_self) ?_ ?_
    · refine letOp1_wf (.neg rt.toQbeTy)
        (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) hb) fun _ _ =>
        emitIntWidthCast_wf false rt.width lt.width (.var List.mem_cons_self) fun hG hc =>
          emitShiftRaw_wf (!isLeft) lt
            (argRel_mono (fun _ hp => hG _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) ha)
            hc fun _ hr => .jump List.mem_cons_self (.cons hr .nil)
    · refine emitIntWidthCast_wf false rt.width lt.width
        (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) hb) fun hG hc =>
        emitShiftRaw_wf isLeft lt
          (argRel_mono (fun _ hp => hG _ (List.mem_cons_of_mem _ hp)) ha) hc
          fun _ hr => .jump List.mem_cons_self (.cons hr .nil)
  · rw [ite_eq_right hs, ite_eq_right hs]
    exact emitIntWidthCast_wf false rt.width lt.width hb fun hG hc =>
      emitShiftRaw_wf isLeft lt (argRel_mono hG ha) hc fun hG2 hr =>
        hk (fun _ hp => hG2 _ (hG _ hp)) (fun _ hp => hp) (.cons hr .nil)

private theorem letOp1_tup1_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t₁ tr : Ty}
    (opc : LeanQbe.T.OpCode [t₁] [tr])
    {x₁ : Tup (Arg V₁) [t₁]} {x₂ : Tup (Arg V₂) [t₁]}
    (hx : TRel (ArgRel G) x₁ x₂)
    {k₁ : Tup (Arg V₁) [tr] → QExpr V₁ L₁ rs} {k₂ : Tup (Arg V₂) [tr] → QExpr V₂ L₂ rs}
    (hk : ∀ {G' D' v₁ v₂}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      TRel (ArgRel G') v₁ v₂ → LeanQbe.T.Wf G' D' (k₁ v₁) (k₂ v₂)) :
    LeanQbe.T.Wf G D (letOp1 opc x₁.1 fun r => k₁ (.var r, ()))
      (letOp1 opc x₂.1 fun r => k₂ (.var r, ())) :=
  letOp1_wf opc (trel_singleton_inv hx) fun _ _ =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
      (.cons (ArgRel.var List.mem_cons_self) .nil)

private theorem letOp2_tup1_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {t₁ t₂ tr : Ty}
    (opc : LeanQbe.T.OpCode [t₁, t₂] [tr])
    {x₁ : Tup (Arg V₁) [t₁]} {x₂ : Tup (Arg V₂) [t₁]}
    {y₁ : Tup (Arg V₁) [t₂]} {y₂ : Tup (Arg V₂) [t₂]}
    (hx : TRel (ArgRel G) x₁ x₂) (hy : TRel (ArgRel G) y₁ y₂)
    {k₁ : Tup (Arg V₁) [tr] → QExpr V₁ L₁ rs} {k₂ : Tup (Arg V₂) [tr] → QExpr V₂ L₂ rs}
    (hk : ∀ {G' D' v₁ v₂}, (∀ p ∈ G, p ∈ G') → (∀ p ∈ D, p ∈ D') →
      TRel (ArgRel G') v₁ v₂ → LeanQbe.T.Wf G' D' (k₁ v₁) (k₂ v₂)) :
    LeanQbe.T.Wf G D (letOp2 opc x₁.1 y₁.1 fun r => k₁ (.var r, ()))
      (letOp2 opc x₂.1 y₂.1 fun r => k₂ (.var r, ())) :=
  letOp2_wf opc (trel_singleton_inv hx) (trel_singleton_inv hy) fun _ _ =>
    hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
      (.cons (ArgRel.var List.mem_cons_self) .nil)

private theorem emitUnOp_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b : HareTy} (op : UnOp a b)
    {x₁ : HVar V₁ a} {x₂ : HVar V₂ a} (hx : TRel (ArgRel G) x₁ x₂)
    {k₁ : HVar V₁ b → QExpr V₁ L₁ rs} {k₂ : HVar V₂ b → QExpr V₂ L₂ rs}
    (hk : ContWf G D b k₁ k₂) :
    LeanQbe.T.Wf G D (emitUnOp op x₁ k₁) (emitUnOp op x₂ k₂) := by
  cases op with
  | intNeg _ | bitNot _ | boolNot => exact letOp1_tup1_wf _ hx hk

private theorem emitBinOp_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a b c : HareTy} (op : BinOp a b c)
    {x₁ : HVar V₁ a} {x₂ : HVar V₂ a} {y₁ : HVar V₁ b} {y₂ : HVar V₂ b}
    (hx : TRel (ArgRel G) x₁ x₂) (hy : TRel (ArgRel G) y₁ y₂)
    {k₁ : HVar V₁ c → QExpr V₁ L₁ rs} {k₂ : HVar V₂ c → QExpr V₂ L₂ rs}
    (hk : ContWf G D c k₁ k₂) :
    LeanQbe.T.Wf G D (emitBinOp op x₁ y₁ k₁) (emitBinOp op x₂ y₂ k₂) := by
  cases op with
  | shl lt rt => exact emitShift_wf true lt rt (trel_singleton_inv hx) (trel_singleton_inv hy) hk
  | shr lt rt => exact emitShift_wf false lt rt (trel_singleton_inv hx) (trel_singleton_inv hy) hk
  | boolEq =>
      exact letOp2_wf (.xor .bool) (trel_singleton_inv hx) (trel_singleton_inv hy) fun _ _ =>
        letOp1_wf (.not .bool) (.var List.mem_cons_self) fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) (fun _ hp => hp)
            (.cons (.var List.mem_cons_self) .nil)
  | add _ | sub _ | mul _ | div _ | rem _ | bitAnd _ | bitOr _ | bitXor _ | intCmp _ _
  | boolXor | boolNe | runeCmp _ | ptrEq _ | ptrNe _ | nullablePtrEq _ | nullablePtrNe _ =>
      exact letOp2_tup1_wf _ hx hy hk

private theorem emitTaggedNarrow_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {ts : List HareTy} {t : HareTy} (m : Member t ts)
    {x₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ts)}
    {x₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ts)}
    (hx : TRel (ArgRel G) x₁ x₂)
    {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs}
    (hk : ContWf G D t k₁ k₂) :
    LeanQbe.T.Wf G D (emitTaggedNarrow m x₁ k₁) (emitTaggedNarrow m x₂ k₂) := by
  induction ts with
  | nil => nomatch m
  | cons hd tl ih =>
      cases tl with
      | nil =>
          cases m with
          | here => exact hk (fun _ hp => hp) (fun _ hp => hp) hx
          | there m' => nomatch m'
      | cons u ms =>
          rcases x₁ with ⟨_, _⟩; rcases x₂ with ⟨_, _⟩
          have ⟨ht, hr⟩ := trel_pair_inv hx
          have hsp := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysTagged (u :: ms)) hr
          cases m with
          | here =>
              exact .jnz ht (hk (fun _ hp => hp) (fun _ hp => hp) hsp.1)
                (emitAbort_wf .typeAssertFail)
          | there m' =>
              exact .jnz ht (emitAbort_wf .typeAssertFail) (ih m' hsp.2)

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
      exact .let_ (.mk _ (.cons hx' (.cons (ArgRel.imm (t := qi64) 0#64) .nil)))
        fun (_, ()) (_, ()) =>
        .jnz (.var List.mem_cons_self) (emitAbort_wf .nullCastFail)
          (hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
            (.cons (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) hx') .nil))
  | nullToNullable _ =>
      exact hk (fun _ hp => hp) (fun _ hp => hp) (.cons (ArgRel.imm (t := qi64) 0#64) .nil)
  | taggedWiden m =>
      exact hk (fun _ hp => hp) (fun _ hp => hp) (trel_injectTaggedArgs m hx)
  | taggedNarrow m =>
      exact emitTaggedNarrow_wf m hx hk
  | runeToU32 | u32ToRune | ptrToUintptr _ | nullablePtrToUintptr _ | uintptrToNullablePtr _
  | uintptrToPtr _ | ptrToNullable _ | errWrap _ | errUnwrap _ | aliasWrap _ _ | aliasUnwrap _ _ =>
      exact hk (fun _ hp => hp) (fun _ hp => hp) hx

private theorem emitIsType_wf
    {ts : List HareTy} {t : HareTy} (m : Member t ts) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {x₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ts)}
      {x₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ts)}
      {k₁ : Arg V₁ .bool → QExpr V₁ L₁ rs} {k₂ : Arg V₂ .bool → QExpr V₂ L₂ rs},
      TRel (ArgRel G) x₁ x₂ →
      ContWf G D .bool (fun r => k₁ r.1) (fun r => k₂ r.1) →
      LeanQbe.T.Wf G D (emitIsType m x₁ k₁) (emitIsType m x₂ k₂) := by
  induction ts with
  | nil => nomatch m
  | cons hd tl ih =>
      intro G D x₁ x₂ k₁ k₂ hx hk
      cases tl with
      | nil =>
          cases m with
          | here =>
              exact hk (fun _ hp => hp) (fun _ hp => hp)
                (.cons (ArgRel.imm (t := .bool) true) .nil)
          | there m' => nomatch m'
      | cons u ms =>
          rcases x₁ with ⟨_, _⟩; rcases x₂ with ⟨_, _⟩
          have ⟨ht, hr⟩ := trel_pair_inv hx
          cases m with
          | here => exact hk (fun _ hp => hp) (fun _ hp => hp) (.cons ht .nil)
          | there m' =>
              have hsp := trel_tupSplit (as := hd.toQbeTys)
                (bs := HareTy.toQbeTysTagged (u :: ms)) hr
              exact withJoin_wf hk fun _ _ =>
                .jnz ht
                  (.jump List.mem_cons_self (.cons (ArgRel.imm (t := .bool) false) .nil))
                  (ih m' hsp.2 (fun _ hD hr' => .jump (hD _ List.mem_cons_self) hr'))

/-! ### Equality Branch `Wf` (De-Mutualized via `HareTy.induct` + `Wf.weaken_G`) -/

private abbrev EqBranchWfProp (t : HareTy) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {x₁ : HVar V₁ t} {x₂ : HVar V₂ t} (pat : Val t)
    {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
    TRel (ArgRel G) x₁ x₂ → LeanQbe.T.Wf G D e₁ e₂ → LeanQbe.T.Wf G D n₁ n₂ →
    LeanQbe.T.Wf G D (emitEqBranch t x₁ pat e₁ n₁) (emitEqBranch t x₂ pat e₂ n₂)

private theorem emitEqBranchTuple_wf (ts : List HareTy)
    (ih : ∀ t ∈ ts, @EqBranchWfProp V₁ V₂ L₁ L₂ rs t) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {x₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts)}
      {x₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts)} (pat : ValTuple ts)
      {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
      TRel (ArgRel G) x₁ x₂ → LeanQbe.T.Wf G D e₁ e₂ → LeanQbe.T.Wf G D n₁ n₂ →
      LeanQbe.T.Wf G D (emitEqBranchTuple ts x₁ pat e₁ n₁) (emitEqBranchTuple ts x₂ pat e₂ n₂) := by
  induction ts with
  | nil =>
      intro _ _ x₁ x₂ pat _ _ _ _ _ he _
      cases x₁; cases x₂; cases pat
      exact he
  | cons hd tl ihtl =>
      intro _ _ _ _ (p, ps) _ _ _ _ hx he hn
      have ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) hx
      exact ih hd List.mem_cons_self p h1
        (ihtl (fun t ht => ih t (List.mem_cons_of_mem _ ht)) ps h2 he hn) hn

private theorem emitEqBranchStruct_wf (fs : StructFields)
    (ih : ∀ f ∈ fs, @EqBranchWfProp V₁ V₂ L₁ L₂ rs f.2) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {x₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs)}
      {x₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs)} (pat : ValStruct fs)
      {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
      TRel (ArgRel G) x₁ x₂ → LeanQbe.T.Wf G D e₁ e₂ → LeanQbe.T.Wf G D n₁ n₂ →
      LeanQbe.T.Wf G D (emitEqBranchStruct fs x₁ pat e₁ n₁)
        (emitEqBranchStruct fs x₂ pat e₂ n₂) := by
  induction fs with
  | nil =>
      intro _ _ x₁ x₂ pat _ _ _ _ _ he _
      cases x₁; cases x₂; cases pat
      exact he
  | cons f tl ihtl =>
      rcases f with ⟨_, hd⟩
      intro _ _ _ _ (p, ps) _ _ _ _ hx he hn
      have ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) hx
      exact ih (_, hd) List.mem_cons_self p h1
        (ihtl (fun f' hf' => ih f' (List.mem_cons_of_mem _ hf')) ps h2 he hn) hn

private theorem emitEqBranchTagged_wf (ms : List HareTy)
    (ih : ∀ t ∈ ms, @EqBranchWfProp V₁ V₂ L₁ L₂ rs t) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {x₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ms)}
      {x₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ms)} (pat : ValTagged ms)
      {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs},
      TRel (ArgRel G) x₁ x₂ → LeanQbe.T.Wf G D e₁ e₂ → LeanQbe.T.Wf G D n₁ n₂ →
      LeanQbe.T.Wf G D (emitEqBranchTagged ms x₁ pat e₁ n₁)
        (emitEqBranchTagged ms x₂ pat e₂ n₂) := by
  induction ms with
  | nil => intro _ _ _ _ pat; nomatch pat
  | cons hd tl ihtl =>
      intro _ _ x₁ x₂ pat _ _ _ _ hx he hn
      cases tl with
      | nil =>
          cases pat with
          | inl p => exact ih hd List.mem_cons_self p hx he hn
          | inr e => nomatch e
      | cons u rest =>
          rcases x₁ with ⟨_, _⟩; rcases x₂ with ⟨_, _⟩
          have ⟨ht, hr⟩ := trel_pair_inv hx
          have hsp := trel_tupSplit (as := hd.toQbeTys)
            (bs := HareTy.toQbeTysTagged (u :: rest)) hr
          cases pat with
          | inl p => exact .jnz ht (ih hd List.mem_cons_self p hsp.1 he hn) hn
          | inr r =>
              exact .jnz ht hn
                (ihtl (fun t ht' => ih t (List.mem_cons_of_mem _ ht')) r hsp.2 he hn)

private theorem cmpEqJnz_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {w : Nat}
    {a₁ : Arg V₁ (.bits w)} {a₂ : Arg V₂ (.bits w)}
    (ha : ArgRel G (.bits w) a₁ a₂) (c : BitVec w)
    {e₁ n₁ : QExpr V₁ L₁ rs} {e₂ n₂ : QExpr V₂ L₂ rs}
    (he : LeanQbe.T.Wf G D e₁ e₂) (hn : LeanQbe.T.Wf G D n₁ n₂) :
    LeanQbe.T.Wf G D
      (.let_ (LeanQbe.T.op2 (.cmp .eq (.bits w)) a₁ (.imm c)) fun (b, ()) => .jnz (.var b) e₁ n₁)
      (.let_ (LeanQbe.T.op2 (.cmp .eq (.bits w)) a₂ (.imm c)) fun (b, ()) => .jnz (.var b) e₂ n₂) :=
  .let_ (.mk _ (.cons ha (.cons (ArgRel.imm (t := .bits w) c) .nil))) fun _ _ =>
    .jnz (.var List.mem_cons_self)
      (he.weaken_G (fun _ hp => List.mem_cons_of_mem _ hp))
      (hn.weaken_G (fun _ hp => List.mem_cons_of_mem _ hp))

private theorem emitEqBranch_wf (t : HareTy) : @EqBranchWfProp V₁ V₂ L₁ L₂ rs t := by
  induction t using HareTy.induct with
  | int _ =>
      intro _ _ (_, ()) (_, ()) pat _ _ _ _ hx he hn
      exact cmpEqJnz_wf (trel_singleton_inv hx) pat he hn
  | bool =>
      intro _ _ (_, ()) (_, ()) pat _ _ _ _ hx he hn
      cases pat
      · exact .jnz (trel_singleton_inv hx) hn he
      · exact .jnz (trel_singleton_inv hx) he hn
  | rune =>
      intro _ _ (_, ()) (_, ()) pat _ _ _ _ hx he hn
      exact cmpEqJnz_wf (trel_singleton_inv hx) pat he hn
  | void | done | null =>
      intro _ _ () () () _ _ _ _ _ he _
      exact he
  | never =>
      intro _ _ _ _ pat
      nomatch pat
  | ptr _ =>
      intro _ _ (_, ()) (_, ()) pat _ _ _ _ hx he hn
      exact cmpEqJnz_wf (trel_singleton_inv hx) pat.addr he hn
  | nullablePtr _ =>
      intro _ _ (_, ()) (_, ()) pat _ _ _ _ hx he hn
      exact cmpEqJnz_wf (trel_singleton_inv hx) (nullablePtrAddr pat) he hn
  | slice _ =>
      intro _ _ (_, _, _, ()) (_, _, _, ()) pat _ _ _ _ hx he hn
      have ⟨hd, hl, hc⟩ := trel_triple_inv hx
      exact cmpEqJnz_wf hd pat.dataAddr
        (cmpEqJnz_wf hl pat.len (cmpEqJnz_wf hc pat.cap he hn) hn) hn
  | err _ ih | alias _ _ ih =>
      intro _ _ _ _ pat _ _ _ _ hx he hn
      exact ih pat hx he hn
  | tuple ts ih =>
      intro _ _ _ _ pat _ _ _ _ hx he hn
      exact emitEqBranchTuple_wf ts ih pat hx he hn
  | struct _ _ fs ih =>
      intro _ _ _ _ pat _ _ _ _ hx he hn
      exact emitEqBranchStruct_wf fs ih pat hx he hn
  | tagged ms ih =>
      intro _ _ _ _ pat _ _ _ _ hx he hn
      exact emitEqBranchTagged_wf ms ih pat hx he hn

/-! ### Memory Load `Wf` (De-Mutualized via `HareTy.induct`) -/

private abbrev LoadHareWfProp (t : HareTy) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
    {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs},
    ArgRel G qi64 a₁ a₂ → ContWf G D t k₁ k₂ →
    LeanQbe.T.Wf G D (emitLoadHare t a₁ k₁) (emitLoadHare t a₂ k₂)

private theorem emitLoadTuple_wf (ts : List HareTy)
    (ih : ∀ t ∈ ts, @LoadHareWfProp V₁ V₂ L₁ L₂ rs t) :
    ∀ (cursor : Nat) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
      {k₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts) → QExpr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts) → QExpr V₂ L₂ rs},
      ArgRel G qi64 a₁ a₂ → ContWf G D (.tuple ts) k₁ k₂ →
      LeanQbe.T.Wf G D (emitLoadTuple a₁ cursor ts k₁) (emitLoadTuple a₂ cursor ts k₂) := by
  induction ts with
  | nil =>
      intro _ _ _ _ _ _ _ _ hk
      exact hk (fun _ hp => hp) (fun _ hp => hp) .nil
  | cons hd tl ihtl =>
      intro cursor _ _ _ _ _ _ ha hk
      exact emitAddOff_wf ha (alignUp cursor hd.align) fun hG1 hea =>
        ih hd List.mem_cons_self hea fun hG2 hD2 hv =>
          ihtl (fun t ht => ih t (List.mem_cons_of_mem _ ht))
            (alignUp cursor hd.align + hd.byteSize)
            (argRel_mono (fun _ hp => hG2 _ (hG1 _ hp)) ha)
            (fun hG3 hD3 hvs =>
              hk (fun _ hp => hG3 _ (hG2 _ (hG1 _ hp))) (fun _ hp => hD3 _ (hD2 _ hp))
                (trel_tupAppend (TRel.argRel_weaken hG3 hv) hvs))

private theorem emitLoadStruct_wf (packed : Bool) (fs : StructFields)
    (ih : ∀ f ∈ fs, @LoadHareWfProp V₁ V₂ L₁ L₂ rs f.2) :
    ∀ (cursor : Nat) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
      {k₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs) → QExpr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs) → QExpr V₂ L₂ rs},
      ArgRel G qi64 a₁ a₂ → ContWf G D (.struct "" packed fs) k₁ k₂ →
      LeanQbe.T.Wf G D (emitLoadStruct packed a₁ cursor fs k₁)
        (emitLoadStruct packed a₂ cursor fs k₂) := by
  induction fs with
  | nil =>
      intro _ _ _ _ _ _ _ _ hk
      exact hk (fun _ hp => hp) (fun _ hp => hp) .nil
  | cons f tl ihtl =>
      rcases f with ⟨_, hd⟩
      intro cursor _ _ _ _ _ _ ha hk
      let off := if packed then cursor else alignUp cursor hd.align
      exact emitAddOff_wf ha off fun hG1 hea =>
        ih (_, hd) List.mem_cons_self hea fun hG2 hD2 hv =>
          ihtl (fun f' hf' => ih f' (List.mem_cons_of_mem _ hf')) (off + hd.byteSize)
            (argRel_mono (fun _ hp => hG2 _ (hG1 _ hp)) ha)
            (fun hG3 hD3 hvs =>
              hk (fun _ hp => hG3 _ (hG2 _ (hG1 _ hp))) (fun _ hp => hD3 _ (hD2 _ hp))
                (trel_tupAppend (TRel.argRel_weaken hG3 hv) hvs))

private theorem emitLoadTagged_wf (ms : List HareTy)
    (ih : ∀ t ∈ ms, @LoadHareWfProp V₁ V₂ L₁ L₂ rs t) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64} {t₁ : Arg V₁ qi32} {t₂ : Arg V₂ qi32}
      {k₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ms) → QExpr V₁ L₁ rs}
      {k₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ms) → QExpr V₂ L₂ rs},
      ArgRel G qi64 a₁ a₂ → ArgRel G qi32 t₁ t₂ → ContWf G D (.tagged ms) k₁ k₂ →
      LeanQbe.T.Wf G D (emitLoadTagged a₁ t₁ ms k₁) (emitLoadTagged a₂ t₂ ms k₂) := by
  induction ms with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _; exact .hlt
  | cons hd tl ihtl =>
      intro _ _ _ _ _ _ _ _ ha ht hk
      cases tl with
      | nil =>
          exact .let_ (.mk _ (.cons (ArgRel.imm (t := qi32) hd.typeId) (.cons ht .nil))) fun _ _ =>
            .jnz (.var List.mem_cons_self)
              (emitAddOff_wf (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ha)
                (alignUp 4 hd.align) fun hG1 hea =>
                  ih hd List.mem_cons_self hea
                    (hk.weaken (fun _ hp => hG1 _ (List.mem_cons_of_mem _ hp)) (fun _ hp => hp)))
              .hlt
      | cons u rest =>
          exact .let_ (.mk _ (.cons (ArgRel.imm (t := qi32) hd.typeId) (.cons ht .nil))) fun _ _ =>
            .jnz (.var List.mem_cons_self)
              (emitAddOff_wf (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ha)
                (alignUp 4 hd.align) fun hG1 hea =>
                  ih hd List.mem_cons_self hea fun hG2 hD2 hv =>
                    hk (fun _ hp => hG2 _ (hG1 _ (List.mem_cons_of_mem _ hp))) hD2
                      (.cons (ArgRel.imm (t := .bool) true)
                        (trel_tupAppend hv (trel_defaultArgs _))))
              (ihtl (fun t ht' => ih t (List.mem_cons_of_mem _ ht'))
                (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ha)
                (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ht)
                (fun hG2 hD2 hr =>
                  hk (fun _ hp => hG2 _ (List.mem_cons_of_mem _ hp)) hD2
                    (.cons (ArgRel.imm (t := .bool) false)
                      (trel_tupAppend (trel_defaultArgs _) hr))))

private theorem emitLoadHare_wf (t : HareTy) : @LoadHareWfProp V₁ V₂ L₁ L₂ rs t := by
  induction t using HareTy.induct with
  | int _ | bool | rune | ptr _ | nullablePtr _ =>
      intro _ _ _ _ _ _ ha hk
      exact .load _ ha fun _ _ =>
        hk (fun _ hp => List.mem_cons_of_mem _ hp) (fun _ hp => hp)
          (.cons (.var List.mem_cons_self) .nil)
  | void | done | null =>
      intro _ _ _ _ _ _ _ hk
      exact hk (fun _ hp => hp) (fun _ hp => hp) .nil
  | never =>
      intro _ _ _ _ _ _ _ _
      exact .hlt
  | slice _ =>
      intro _ _ _ _ _ _ ha hk
      exact .load qi64 ha fun _ _ =>
        letOp2_wf (.add qi64) (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ha)
          (.imm 8#64) fun _ _ =>
        .load qi64 (.var List.mem_cons_self) fun _ _ =>
        letOp2_wf (.add qi64)
          (argRel_mono (fun _ hp =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))) ha)
          (.imm 16#64) fun _ _ =>
        .load qi64 (.var List.mem_cons_self) fun _ _ =>
          hk (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))))
            (fun _ hp => hp)
            (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
              (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                (.cons (.var List.mem_cons_self) .nil)))
  | err _ ih | alias _ _ ih =>
      intro _ _ _ _ _ _ ha hk
      exact ih ha hk
  | tuple ts ih =>
      intro _ _ _ _ _ _ ha hk
      exact emitLoadTuple_wf ts ih 0 ha hk
  | struct _ packed fs ih =>
      intro _ _ _ _ _ _ ha hk
      exact emitLoadStruct_wf packed fs ih 0 ha hk
  | tagged ms ih =>
      intro _ _ _ _ _ _ ha hk
      exact withJoin_wf hk fun _ _ =>
        .load qi32 ha fun _ _ =>
          emitLoadTagged_wf ms ih (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ha)
            (.var List.mem_cons_self) (fun _ hD hr => .jump (hD _ List.mem_cons_self) hr)

/-! ### Memory Store `Wf` (De-Mutualized via `HareTy.induct` + `Wf.weaken_G`) -/

private abbrev StoreHareWfProp (t : HareTy) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
    {v₁ : HVar V₁ t} {v₂ : HVar V₂ t} {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
    ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ → LeanQbe.T.Wf G D k₁ k₂ →
    LeanQbe.T.Wf G D (emitStoreHare t a₁ v₁ k₁) (emitStoreHare t a₂ v₂ k₂)

private theorem emitStoreTuple_wf (ts : List HareTy)
    (ih : ∀ t ∈ ts, @StoreHareWfProp V₁ V₂ L₁ L₂ rs t) :
    ∀ (cursor : Nat) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
      {v₁ : Tup (Arg V₁) (HareTy.toQbeTysList ts)}
      {v₂ : Tup (Arg V₂) (HareTy.toQbeTysList ts)}
      {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
      ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ → LeanQbe.T.Wf G D k₁ k₂ →
      LeanQbe.T.Wf G D (emitStoreTuple a₁ cursor ts v₁ k₁)
        (emitStoreTuple a₂ cursor ts v₂ k₂) := by
  induction ts with
  | nil =>
      intro _ _ _ _ _ () () _ _ _ _ hk
      exact hk
  | cons hd tl ihtl =>
      intro cursor _ _ _ _ _ _ _ _ ha hv hk
      let off := alignUp cursor hd.align
      have ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysList tl) hv
      exact emitAddOff_wf ha off fun hG1 hea =>
        ih hd List.mem_cons_self hea (TRel.argRel_weaken hG1 h1)
          (ihtl (fun t ht => ih t (List.mem_cons_of_mem _ ht)) (off + hd.byteSize)
            (argRel_mono hG1 ha) (TRel.argRel_weaken hG1 h2) (hk.weaken_G hG1))

private theorem emitStoreStruct_wf (packed : Bool) (fs : StructFields)
    (ih : ∀ f ∈ fs, @StoreHareWfProp V₁ V₂ L₁ L₂ rs f.2) :
    ∀ (cursor : Nat) {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
      {v₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs)}
      {v₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs)}
      {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
      ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ → LeanQbe.T.Wf G D k₁ k₂ →
      LeanQbe.T.Wf G D (emitStoreStruct packed a₁ cursor fs v₁ k₁)
        (emitStoreStruct packed a₂ cursor fs v₂ k₂) := by
  induction fs with
  | nil =>
      intro _ _ _ _ _ () () _ _ _ _ hk
      exact hk
  | cons f tl ihtl =>
      rcases f with ⟨_, hd⟩
      intro cursor _ _ _ _ _ _ _ _ ha hv hk
      let off := if packed then cursor else alignUp cursor hd.align
      have ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys) (bs := HareTy.toQbeTysFields tl) hv
      exact emitAddOff_wf ha off fun hG1 hea =>
        ih (_, hd) List.mem_cons_self hea (TRel.argRel_weaken hG1 h1)
          (ihtl (fun f' hf' => ih f' (List.mem_cons_of_mem _ hf')) (off + hd.byteSize)
            (argRel_mono hG1 ha) (TRel.argRel_weaken hG1 h2) (hk.weaken_G hG1))

private theorem emitStoreTagged_wf (ms : List HareTy)
    (ih : ∀ t ∈ ms, @StoreHareWfProp V₁ V₂ L₁ L₂ rs t) :
    ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
      {a₁ : Arg V₁ qi64} {a₂ : Arg V₂ qi64}
      {v₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ms)}
      {v₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ms)}
      {k₁ : QExpr V₁ L₁ rs} {k₂ : QExpr V₂ L₂ rs},
      ArgRel G qi64 a₁ a₂ → TRel (ArgRel G) v₁ v₂ → LeanQbe.T.Wf G D k₁ k₂ →
      LeanQbe.T.Wf G D (emitStoreTagged a₁ ms v₁ k₁) (emitStoreTagged a₂ ms v₂ k₂) := by
  induction ms with
  | nil =>
      intro _ _ _ _ () () _ _ _ _ _
      exact .hlt
  | cons hd tl ihtl =>
      intro _ _ _ _ v₁ v₂ _ _ ha hv hk
      cases tl with
      | nil =>
          exact .store (ArgRel.imm (t := qi32) hd.typeId) ha <|
            emitAddOff_wf ha (alignUp 4 hd.align) fun hG1 hea =>
              ih hd List.mem_cons_self hea (TRel.argRel_weaken hG1 hv) (hk.weaken_G hG1)
      | cons u rest =>
          rcases v₁ with ⟨_, _⟩; rcases v₂ with ⟨_, _⟩
          have ⟨ht, hr⟩ := trel_pair_inv hv
          have ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys)
            (bs := HareTy.toQbeTysTagged (u :: rest)) hr
          exact .jnz ht
            (.store (ArgRel.imm (t := qi32) hd.typeId) ha <|
              emitAddOff_wf ha (alignUp 4 hd.align) fun hG1 hea =>
                ih hd List.mem_cons_self hea (TRel.argRel_weaken hG1 h1) (hk.weaken_G hG1))
            (ihtl (fun t ht' => ih t (List.mem_cons_of_mem _ ht')) ha h2 hk)

private theorem emitStoreHare_wf (t : HareTy) : @StoreHareWfProp V₁ V₂ L₁ L₂ rs t := by
  induction t using HareTy.induct with
  | int _ | bool | rune | ptr _ | nullablePtr _ =>
      intro _ _ _ _ (_, ()) (_, ()) _ _ ha hv hk
      exact .store (trel_singleton_inv hv) ha hk
  | void | done =>
      intro _ _ _ _ () () _ _ _ _ hk
      exact hk
  | never =>
      intro _ _ _ _ () () _ _ _ _ _
      exact .hlt
  | null =>
      intro _ _ _ _ () () _ _ ha _ hk
      exact .store (ArgRel.imm (t := qi64) 0#64) ha hk
  | slice _ =>
      intro _ _ _ _ (_, _, _, ()) (_, _, _, ()) _ _ ha hv hk
      have ⟨hd, hl, hc⟩ := trel_triple_inv hv
      exact .store hd ha <|
        letOp2_wf (.add qi64) ha (.imm 8#64) fun _ _ =>
        .store (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) hl)
          (.var List.mem_cons_self) <|
        letOp2_wf (.add qi64) (argRel_mono (fun _ hp => List.mem_cons_of_mem _ hp) ha)
          (.imm 16#64) fun _ _ =>
        .store (argRel_mono (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) hc)
          (.var List.mem_cons_self)
          (hk.weaken_G (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
  | err _ ih | alias _ _ ih =>
      intro _ _ _ _ _ _ _ _ ha hv hk
      exact ih ha hv hk
  | tuple ts ih =>
      intro _ _ _ _ _ _ _ _ ha hv hk
      exact emitStoreTuple_wf ts ih 0 ha hv hk
  | struct _ packed fs ih =>
      intro _ _ _ _ _ _ _ _ ha hv hk
      exact emitStoreStruct_wf packed fs ih 0 ha hv hk
  | tagged ms ih =>
      intro _ _ _ _ _ _ _ _ ha hv hk
      exact withJoinUnit_wf hk fun _ _ =>
        emitStoreTagged_wf ms ih ha hv (.jump List.mem_cons_self .nil)

/-! ### Slice & Defer Unwinding Helpers -/

private theorem sliceIndexBody_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {elemTy : HareTy}
    {d₁ l₁ i₁ : Arg V₁ qi64} {d₂ l₂ i₂ : Arg V₂ qi64}
    (hd : ArgRel G qi64 d₁ d₂) (hl : ArgRel G qi64 l₁ l₂) (hi : ArgRel G qi64 i₁ i₂)
    {k₁ : HVar V₁ elemTy → QExpr V₁ L₁ rs} {k₂ : HVar V₂ elemTy → QExpr V₂ L₂ rs}
    (hk : ContWf G D elemTy k₁ k₂) :
    LeanQbe.T.Wf G D
      (letOp2 (.cmp .ult qi64) i₁ l₁ fun inB =>
       .jnz (.var inB)
         (letOp2 (.mul qi64) i₁ (.imm (BitVec.ofNat 64 elemTy.stride)) fun off =>
          letOp2 (.add qi64) d₁ (.var off) fun ea => emitLoadHare elemTy (.var ea) k₁)
         (emitAbort .indexOob))
      (letOp2 (.cmp .ult qi64) i₂ l₂ fun inB =>
       .jnz (.var inB)
         (letOp2 (.mul qi64) i₂ (.imm (BitVec.ofNat 64 elemTy.stride)) fun off =>
          letOp2 (.add qi64) d₂ (.var off) fun ea => emitLoadHare elemTy (.var ea) k₂)
         (emitAbort .indexOob)) :=
  letOp2_wf (.cmp .ult qi64) hi hl fun _ _ =>
  .jnz (.var List.mem_cons_self)
    (letOp2_wf (.mul qi64) (argRel_mono (fun _ q => List.mem_cons_of_mem _ q) hi) (.imm _)
      fun _ _ =>
     letOp2_wf (.add qi64)
       (argRel_mono (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)) hd)
       (.var List.mem_cons_self) fun _ _ =>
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
      (letOp2 (.mul qi64) i₁ (.imm (BitVec.ofNat 64 elemTy.stride)) fun off =>
       letOp2 (.add qi64) d₁ (.var off) fun ea => emitStoreHare elemTy (.var ea) v₁ (k₁ ()))
      (letOp2 (.mul qi64) i₂ (.imm (BitVec.ofNat 64 elemTy.stride)) fun off =>
       letOp2 (.add qi64) d₂ (.var off) fun ea => emitStoreHare elemTy (.var ea) v₂ (k₂ ())) :=
  letOp2_wf (.mul qi64) hi (.imm _) fun _ _ =>
  letOp2_wf (.add qi64) (argRel_mono (fun _ q => List.mem_cons_of_mem _ q) hd)
    (.var List.mem_cons_self) fun _ _ =>
    emitStoreHare_wf elemTy (.var List.mem_cons_self)
      (TRel.argRel_weaken (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)) hv)
      (hk (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)) (fun _ q => q) .nil)

private theorem subsliceBody_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {elemTy : HareTy}
    {d₁ l₁ c₁ lo₁ hi₁ : Arg V₁ qi64} {d₂ l₂ c₂ lo₂ hi₂ : Arg V₂ qi64}
    (hd : ArgRel G qi64 d₁ d₂) (hl : ArgRel G qi64 l₁ l₂) (hc : ArgRel G qi64 c₁ c₂)
    (hlo : ArgRel G qi64 lo₁ lo₂) (hhi : ArgRel G qi64 hi₁ hi₂)
    {k₁ : HVar V₁ (.slice elemTy) → QExpr V₁ L₁ rs}
    {k₂ : HVar V₂ (.slice elemTy) → QExpr V₂ L₂ rs}
    (hk : ContWf G D (.slice elemTy) k₁ k₂) :
    LeanQbe.T.Wf G D
      (letOp2 (.cmp .ule qi64) lo₁ hi₁ fun ok1 =>
       letOp2 (.cmp .ule qi64) hi₁ l₁ fun ok2 =>
       letOp2 (.and .bool) (.var ok1) (.var ok2) fun ok =>
       .jnz (.var ok)
         (letOp2 (.mul qi64) lo₁ (.imm (BitVec.ofNat 64 elemTy.stride)) fun off =>
          letOp2 (.add qi64) d₁ (.var off) fun d' =>
          letOp2 (.sub qi64) hi₁ lo₁ fun l' =>
          letOp2 (.sub qi64) c₁ lo₁ fun c' =>
            k₁ (.var d', .var l', .var c', ()))
         (emitAbort .sliceOob))
      (letOp2 (.cmp .ule qi64) lo₂ hi₂ fun ok1 =>
       letOp2 (.cmp .ule qi64) hi₂ l₂ fun ok2 =>
       letOp2 (.and .bool) (.var ok1) (.var ok2) fun ok =>
       .jnz (.var ok)
         (letOp2 (.mul qi64) lo₂ (.imm (BitVec.ofNat 64 elemTy.stride)) fun off =>
          letOp2 (.add qi64) d₂ (.var off) fun d' =>
          letOp2 (.sub qi64) hi₂ lo₂ fun l' =>
          letOp2 (.sub qi64) c₂ lo₂ fun c' =>
            k₂ (.var d', .var l', .var c', ()))
         (emitAbort .sliceOob)) :=
  letOp2_wf (.cmp .ule qi64) hlo hhi fun _ _ =>
  letOp2_wf (.cmp .ule qi64) (argRel_mono (fun _ q => List.mem_cons_of_mem _ q) hhi)
    (argRel_mono (fun _ q => List.mem_cons_of_mem _ q) hl) fun _ _ =>
  letOp2_wf (.and .bool) (.var (List.mem_cons_of_mem _ List.mem_cons_self))
    (.var List.mem_cons_self) fun _ _ =>
  .jnz (.var List.mem_cons_self)
    (letOp2_wf (.mul qi64)
      (argRel_mono (fun _ q => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))) hlo) (.imm _) fun _ _ =>
     letOp2_wf (.add qi64)
      (argRel_mono (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))) hd)
      (.var List.mem_cons_self) fun _ _ =>
     letOp2_wf (.sub qi64)
      (argRel_mono (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))))) hhi)
      (argRel_mono (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))))) hlo)
      fun _ _ =>
     letOp2_wf (.sub qi64)
      (argRel_mono (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))) hc)
      (argRel_mono (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))) hlo) fun _ _ =>
      hk (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q)))))))
        (fun _ q => q)
        (.cons (.var (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.cons (.var (List.mem_cons_of_mem _ List.mem_cons_self))
            (.cons (.var List.mem_cons_self) .nil))))
    (emitAbort_wf .sliceOob)

private theorem unwindT_wf {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {ds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {ds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    (hds : ListRel (DeferWf G D) ds₁ ds₂) :
    ∀ {n : Nat} {e₁ : QExpr V₁ L₁ rs} {e₂ : QExpr V₂ L₂ rs},
      LeanQbe.T.Wf G D e₁ e₂ → LeanQbe.T.Wf G D (unwindT n ds₁ e₁) (unwindT n ds₂ e₂) := by
  induction hds with
  | nil =>
      intro n _ _ he
      cases n <;> exact he
  | cons hd _ ih =>
      intro n _ _ he
      cases n with
      | zero => exact he
      | succ m => exact hd (fun _ hp => hp) (fun _ hp => hp) (ih he)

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

/-! ## 4. Main Structural `Wf` Theorem for `compileExpr` (De-Mutualized via `wf_rec_bundle`) -/

private abbrev ExprCompileWf {retTy t : HareTy}
    (Gv : VarCtx (HVar V₁) (HVar V₂)) (Gl : LblCtx (HLabel L₁) (HLabel L₂)) (Gf : FnCtx HFn HFn)
    (e₁ : Expr (HVar V₁) (HLabel L₁) HFn retTy t)
    (e₂ : Expr (HVar V₂) (HLabel L₂) HFn retTy t) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs}
    {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs} {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
    CompileCtxWf Gv Gl Gf G D cds₁ cds₂ →
    ContWf G D t k₁ k₂ →
    ContWf G D retTy retK₁ retK₂ →
    LeanQbe.T.Wf G D (compileExpr cds₁ k₁ retK₁ e₁) (compileExpr cds₂ k₂ retK₂ e₂)

private abbrev ExprListCompileWf {retTy : HareTy} {ts : List HareTy}
    (Gv : VarCtx (HVar V₁) (HVar V₂)) (Gl : LblCtx (HLabel L₁) (HLabel L₂)) (Gf : FnCtx HFn HFn)
    (es₁ : ExprList (HVar V₁) (HLabel L₁) HFn retTy ts)
    (es₂ : ExprList (HVar V₂) (HLabel L₂) HFn retTy ts) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    {k₁ : Tup (HVar V₁) ts → QExpr V₁ L₁ rs} {k₂ : Tup (HVar V₂) ts → QExpr V₂ L₂ rs}
    {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs} {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
    CompileCtxWf Gv Gl Gf G D cds₁ cds₂ →
    TupListContWf G D ts k₁ k₂ →
    ContWf G D retTy retK₁ retK₂ →
    LeanQbe.T.Wf G D (compileExprList cds₁ k₁ retK₁ es₁) (compileExprList cds₂ k₂ retK₂ es₂)

private abbrev ExprFieldsCompileWf {retTy : HareTy} {fs : StructFields}
    (Gv : VarCtx (HVar V₁) (HVar V₂)) (Gl : LblCtx (HLabel L₁) (HLabel L₂)) (Gf : FnCtx HFn HFn)
    (es₁ : ExprFields (HVar V₁) (HLabel L₁) HFn retTy fs)
    (es₂ : ExprFields (HVar V₂) (HLabel L₂) HFn retTy fs) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    {k₁ : Tup (Arg V₁) (HareTy.toQbeTysFields fs) → QExpr V₁ L₁ rs}
    {k₂ : Tup (Arg V₂) (HareTy.toQbeTysFields fs) → QExpr V₂ L₂ rs}
    {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs} {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
    CompileCtxWf Gv Gl Gf G D cds₁ cds₂ →
    ContWf G D (.struct "" false fs) k₁ k₂ →
    ContWf G D retTy retK₁ retK₂ →
    LeanQbe.T.Wf G D (compileExprFields cds₁ k₁ retK₁ es₁) (compileExprFields cds₂ k₂ retK₂ es₂)

private abbrev MatchArmsCompileWf {retTy resTy : HareTy} {ts : List HareTy}
    (Gv : VarCtx (HVar V₁) (HVar V₂)) (Gl : LblCtx (HLabel L₁) (HLabel L₂)) (Gf : FnCtx HFn HFn)
    (as₁ : MatchArms (HVar V₁) (HLabel L₁) HFn retTy resTy ts)
    (as₂ : MatchArms (HVar V₂) (HLabel L₂) HFn retTy resTy ts) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    {v₁ : Tup (Arg V₁) (HareTy.toQbeTysTagged ts)}
    {v₂ : Tup (Arg V₂) (HareTy.toQbeTysTagged ts)}
    {k₁ : HVar V₁ resTy → QExpr V₁ L₁ rs} {k₂ : HVar V₂ resTy → QExpr V₂ L₂ rs}
    {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs} {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
    CompileCtxWf Gv Gl Gf G D cds₁ cds₂ →
    TRel (ArgRel G) v₁ v₂ →
    ContWf G D resTy k₁ k₂ →
    ContWf G D retTy retK₁ retK₂ →
    LeanQbe.T.Wf G D (compileMatchArms cds₁ k₁ retK₁ v₁ as₁)
      (compileMatchArms cds₂ k₂ retK₂ v₂ as₂)

private abbrev SwitchCasesCompileWf {retTy scrutTy resTy : HareTy}
    (Gv : VarCtx (HVar V₁) (HVar V₂)) (Gl : LblCtx (HLabel L₁) (HLabel L₂)) (Gf : FnCtx HFn HFn)
    (cs₁ : SwitchCases (HVar V₁) (HLabel L₁) HFn retTy scrutTy resTy)
    (cs₂ : SwitchCases (HVar V₂) (HLabel L₂) HFn retTy scrutTy resTy) : Prop :=
  ∀ {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    {v₁ : HVar V₁ scrutTy} {v₂ : HVar V₂ scrutTy}
    {k₁ : HVar V₁ resTy → QExpr V₁ L₁ rs} {k₂ : HVar V₂ resTy → QExpr V₂ L₂ rs}
    {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs} {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs},
    CompileCtxWf Gv Gl Gf G D cds₁ cds₂ →
    TRel (ArgRel G) v₁ v₂ →
    ContWf G D resTy k₁ k₂ →
    ContWf G D retTy retK₁ retK₂ →
    LeanQbe.T.Wf G D (compileSwitchCases cds₁ k₁ retK₁ v₁ cs₁)
      (compileSwitchCases cds₂ k₂ retK₂ v₂ cs₂)

private theorem compileLoop_wf {retTy st t : HareTy}
    {Gv : VarCtx (HVar V₁) (HVar V₂)} {Gl : LblCtx (HLabel L₁) (HLabel L₂)} {Gf : FnCtx HFn HFn}
    {i₁ : Expr (HVar V₁) (HLabel L₁) HFn retTy st}
    {i₂ : Expr (HVar V₂) (HLabel L₂) HFn retTy st}
    {b₁ : HLabel L₁ st → HLabel L₁ t → HVar V₁ st → Expr (HVar V₁) (HLabel L₁) HFn retTy st}
    {b₂ : HLabel L₂ st → HLabel L₂ t → HVar V₂ st → Expr (HVar V₂) (HLabel L₂) HFn retTy st}
    (ihi : @ExprCompileWf V₁ V₂ L₁ L₂ rs retTy st Gv Gl Gf i₁ i₂)
    (ihb : ∀ c₁ c₂ k₁ k₂ s₁ s₂,
      @ExprCompileWf V₁ V₂ L₁ L₂ rs retTy st (⟨st, s₁, s₂⟩ :: Gv)
        (⟨st, c₁, c₂⟩ :: ⟨t, k₁, k₂⟩ :: Gl) Gf (b₁ c₁ k₁ s₁) (b₂ c₂ k₂ s₂)) :
    @ExprCompileWf V₁ V₂ L₁ L₂ rs retTy t Gv Gl Gf (.loop i₁ b₁) (.loop i₂ b₂) :=
  fun hc hk hret =>
    ihi hc
      (fun hG1 hD1 hs0 =>
        .group
          (fun (jc₁, jb₁, ()) (jc₂, jb₂, ()) =>
            .cons
              (fun xs₁ xs₂ =>
                let hc1 := hc.weaken hG1 hD1
                let hc2 := ((hc1.pushLbl jb₁ jb₂).pushLbl jc₁ jc₂).weaken
                  (fun _ q => List.mem_append_right _ q) (fun _ q => q)
                ihb ⟨_, jc₁⟩ ⟨_, jc₂⟩ ⟨_, jb₁⟩ ⟨_, jb₂⟩ _ _
                  (hc2.pushVar (trel_tupVarsToArgs xs₁ xs₂))
                  (fun _ hD2 hs' => .jump (hD2 _ List.mem_cons_self) hs')
                  (hret.weaken (fun _ q => List.mem_append_right _ (hG1 _ q))
                    (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD1 _ q)))))
              (.cons
                (fun ys₁ ys₂ =>
                  hk (fun _ q => List.mem_append_right _ (hG1 _ q))
                    (fun _ q => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD1 _ q)))
                    (trel_tupVarsToArgs ys₁ ys₂))
                .nil))
          (fun _ _ => .jump List.mem_cons_self hs0))
      hret

private theorem compileMatchArmsCons_wf {retTy resTy hd : HareTy} {tl : List HareTy}
    {Gv : VarCtx (HVar V₁) (HVar V₂)} {Gl : LblCtx (HLabel L₁) (HLabel L₂)} {Gf : FnCtx HFn HFn}
    {a₁ : HVar V₁ hd → Expr (HVar V₁) (HLabel L₁) HFn retTy resTy}
    {a₂ : HVar V₂ hd → Expr (HVar V₂) (HLabel L₂) HFn retTy resTy}
    {r₁ : MatchArms (HVar V₁) (HLabel L₁) HFn retTy resTy tl}
    {r₂ : MatchArms (HVar V₂) (HLabel L₂) HFn retTy resTy tl}
    (iha : ∀ x₁ x₂, @ExprCompileWf V₁ V₂ L₁ L₂ rs retTy resTy (⟨hd, x₁, x₂⟩ :: Gv) Gl Gf
      (a₁ x₁) (a₂ x₂))
    (ihr : @MatchArmsCompileWf V₁ V₂ L₁ L₂ rs retTy resTy tl Gv Gl Gf r₁ r₂) :
    @MatchArmsCompileWf V₁ V₂ L₁ L₂ rs retTy resTy (hd :: tl) Gv Gl Gf
      (.cons a₁ r₁) (.cons a₂ r₂) :=
  fun hc hv hk hret => by
    cases tl with
    | nil =>
        cases r₁ with
        | nil =>
            cases r₂ with
            | nil => exact iha _ _ (hc.pushVar hv) hk hret
    | cons u ms =>
        rcases ‹Tup (Arg V₁) (HareTy.toQbeTysTagged (hd :: u :: ms))› with ⟨_, _⟩
        rcases ‹Tup (Arg V₂) (HareTy.toQbeTysTagged (hd :: u :: ms))› with ⟨_, _⟩
        have ⟨ht, hrest⟩ := trel_pair_inv hv
        have ⟨h1, h2⟩ := trel_tupSplit (as := hd.toQbeTys)
          (bs := HareTy.toQbeTysTagged (u :: ms)) hrest
        exact .jnz ht (iha _ _ (hc.pushVar h1) hk hret) (ihr hc h2 hk hret)

private theorem compileExpr_wf_bundle :
    (∀ {retTy t Gv Gl Gf} {e₁ : Expr (HVar V₁) (HLabel L₁) HFn retTy t}
        {e₂ : Expr (HVar V₂) (HLabel L₂) HFn retTy t},
        Expr.Wf Gv Gl Gf e₁ e₂ → @ExprCompileWf V₁ V₂ L₁ L₂ rs retTy t Gv Gl Gf e₁ e₂) ∧
    (∀ {retTy ts Gv Gl Gf} {es₁ : ExprList (HVar V₁) (HLabel L₁) HFn retTy ts}
        {es₂ : ExprList (HVar V₂) (HLabel L₂) HFn retTy ts},
        ExprList.Wf Gv Gl Gf es₁ es₂ →
          @ExprListCompileWf V₁ V₂ L₁ L₂ rs retTy ts Gv Gl Gf es₁ es₂) ∧
    (∀ {retTy fs Gv Gl Gf} {es₁ : ExprFields (HVar V₁) (HLabel L₁) HFn retTy fs}
        {es₂ : ExprFields (HVar V₂) (HLabel L₂) HFn retTy fs},
        ExprFields.Wf Gv Gl Gf es₁ es₂ →
          @ExprFieldsCompileWf V₁ V₂ L₁ L₂ rs retTy fs Gv Gl Gf es₁ es₂) ∧
    (∀ {retTy resTy ts Gv Gl Gf} {as₁ : MatchArms (HVar V₁) (HLabel L₁) HFn retTy resTy ts}
        {as₂ : MatchArms (HVar V₂) (HLabel L₂) HFn retTy resTy ts},
        MatchArms.Wf Gv Gl Gf as₁ as₂ →
          @MatchArmsCompileWf V₁ V₂ L₁ L₂ rs retTy resTy ts Gv Gl Gf as₁ as₂) ∧
    (∀ {retTy scrutTy t Gv Gl Gf} {cs₁ : SwitchCases (HVar V₁) (HLabel L₁) HFn retTy scrutTy t}
        {cs₂ : SwitchCases (HVar V₂) (HLabel L₂) HFn retTy scrutTy t},
        SwitchCases.Wf Gv Gl Gf cs₁ cs₂ →
          @SwitchCasesCompileWf V₁ V₂ L₁ L₂ rs retTy scrutTy t Gv Gl Gf cs₁ cs₂) :=
  wf_rec_bundle
    (m1 := @ExprCompileWf V₁ V₂ L₁ L₂ rs)
    (m2 := @ExprListCompileWf V₁ V₂ L₁ L₂ rs)
    (m3 := @ExprFieldsCompileWf V₁ V₂ L₁ L₂ rs)
    (m4 := @MatchArmsCompileWf V₁ V₂ L₁ L₂ rs)
    (m5 := @SwitchCasesCompileWf V₁ V₂ L₁ L₂ rs)
    -- var, const
    (fun hm => fun hc hk _ => hk (fun _ q => q) (fun _ q => q) (hc.1 _ hm))
    (fun v => fun _ hk _ => hk (fun _ q => q) (fun _ q => q) (trel_constArgs _ v))
    -- unop, binop, cast, isType, isNull
    (fun op ih => fun hc hk hret =>
      ih hc (fun hG hD hx => emitUnOp_wf op hx (hk.weaken hG hD)) hret)
    (fun op ih1 ih2 => fun hc hk hret =>
      ih1 hc (fun hG1 hD1 hx =>
        ih2 (hc.weaken hG1 hD1)
          (fun hG2 hD2 hy =>
            emitBinOp_wf op (TRel.argRel_weaken hG2 hx) hy
              (hk.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
          (hret.weaken hG1 hD1)) hret)
    (fun op ih => fun hc hk hret =>
      ih hc (fun hG hD hx => emitCastOp_wf op hx (hk.weaken hG hD)) hret)
    (fun m ih => fun hc hk hret =>
      ih hc (fun hG hD hx => emitIsType_wf m hx (hk.weaken hG hD)) hret)
    (fun ih => fun hc hk hret =>
      ih hc (fun {G' D'} {x₁ x₂} hG hD hx => by
        rcases x₁ with ⟨_, ⟨⟩⟩; rcases x₂ with ⟨_, ⟨⟩⟩
        exact letOp2_wf (.cmp .eq qi64) (trel_singleton_inv hx) (.imm 0#64) fun _ _ =>
          hk (fun _ q => List.mem_cons_of_mem _ (hG _ q)) hD
            (.cons (.var List.mem_cons_self) .nil)) hret)
    -- mkTuple, projTuple, mkStruct, projStruct
    (fun ih => fun hc hk hret =>
      ih hc (fun hG hD hvs => hk hG hD (trel_joinArgTup hvs)) hret)
    (fun m ih => fun hc hk hret =>
      ih hc (fun hG hD hx => hk hG hD (trel_projTupleArgs m hx)) hret)
    (fun _ _ ih => fun hc hk hret => ih hc hk hret)
    (fun m ih => fun hc hk hret =>
      ih hc (fun hG hD hx => hk hG hD (trel_projStructArgs m hx)) hret)
    -- mkSlice, sliceLen, sliceCap, sliceData
    (fun ihd ihl ihc => fun hc hk hret =>
      ihd hc (fun hG1 hD1 hxd =>
        let hd := trel_singleton_inv hxd
        ihl (hc.weaken hG1 hD1) (fun hG2 hD2 hxl =>
          let hl := trel_singleton_inv hxl
          ihc (hc.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q)))
            (fun hG3 hD3 hxc =>
              hk (fun _ q => hG3 _ (hG2 _ (hG1 _ q))) (fun _ q => hD3 _ (hD2 _ (hD1 _ q)))
                (.cons (argRel_mono (fun _ q => hG3 _ (hG2 _ q)) hd)
                  (.cons (argRel_mono hG3 hl) (.cons (trel_singleton_inv hxc) .nil))))
            (hret.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
          (hret.weaken hG1 hD1)) hret)
    (fun ih => fun hc hk hret =>
      ih hc (fun hG hD hx => hk hG hD (.cons (trel_triple_inv hx).2.1 .nil)) hret)
    (fun ih => fun hc hk hret =>
      ih hc (fun hG hD hx => hk hG hD (.cons (trel_triple_inv hx).2.2 .nil)) hret)
    (fun ih => fun hc hk hret =>
      ih hc (fun hG hD hx => hk hG hD (.cons (trel_triple_inv hx).1 .nil)) hret)
    -- deref, store
    (fun ih => fun hc hk hret =>
      ih hc (fun hG hD hx =>
        emitLoadHare_wf _ (trel_singleton_inv hx) (hk.weaken hG hD)) hret)
    (fun ihp ihv => fun hc hk hret =>
      ihp hc (fun hG1 hD1 hx =>
        let ha := trel_singleton_inv hx
        ihv (hc.weaken hG1 hD1)
          (fun hG2 hD2 hy =>
            emitStoreHare_wf _ (argRel_mono hG2 ha) hy
              (hk (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q)) .nil))
          (hret.weaken hG1 hD1)) hret)
    -- sliceIndex, sliceStore, subslice
    (fun ihs ihi => fun hc hk hret =>
      ihs hc (fun hG1 hD1 hxs =>
        let ⟨hd, hl, _⟩ := trel_triple_inv hxs
        ihi (hc.weaken hG1 hD1)
          (fun hG2 hD2 hxi =>
            sliceIndexBody_wf (argRel_mono hG2 hd) (argRel_mono hG2 hl) (trel_singleton_inv hxi)
              (hk.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
          (hret.weaken hG1 hD1)) hret)
    (fun ihs ihi ihv => fun hc hk hret =>
      ihs hc (fun hG1 hD1 hxs =>
        let ⟨hd, hl, _⟩ := trel_triple_inv hxs
        ihi (hc.weaken hG1 hD1)
          (fun hG2 hD2 hxi =>
            let hi := trel_singleton_inv hxi
            letOp2_wf (.cmp .ult qi64) hi (argRel_mono hG2 hl) fun _ _ =>
            .jnz (.var List.mem_cons_self)
              (ihv (hc.weaken (fun _ q => List.mem_cons_of_mem _ (hG2 _ (hG1 _ q)))
                  (fun _ q => hD2 _ (hD1 _ q)))
                (fun hG3 hD3 hxv =>
                  sliceStoreWrite_wf
                    (argRel_mono (fun _ q => hG3 _ (List.mem_cons_of_mem _ (hG2 _ q))) hd)
                    (argRel_mono (fun _ q => hG3 _ (List.mem_cons_of_mem _ q)) hi)
                    hxv
                    (hk.weaken (fun _ q => hG3 _ (List.mem_cons_of_mem _ (hG2 _ (hG1 _ q))))
                      (fun _ q => hD3 _ (hD2 _ (hD1 _ q)))))
                (hret.weaken (fun _ q => List.mem_cons_of_mem _ (hG2 _ (hG1 _ q)))
                  (fun _ q => hD2 _ (hD1 _ q))))
              (emitAbort_wf .indexOob))
          (hret.weaken hG1 hD1)) hret)
    (fun ihs ihlo ihhi => fun hc hk hret =>
      ihs hc (fun hG1 hD1 hxs =>
        let ⟨hd, hl, hcap⟩ := trel_triple_inv hxs
        ihlo (hc.weaken hG1 hD1)
          (fun hG2 hD2 hxlo =>
            let hlo := trel_singleton_inv hxlo
            ihhi (hc.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q)))
              (fun hG3 hD3 hxhi =>
                subsliceBody_wf
                  (argRel_mono (fun _ q => hG3 _ (hG2 _ q)) hd)
                  (argRel_mono (fun _ q => hG3 _ (hG2 _ q)) hl)
                  (argRel_mono (fun _ q => hG3 _ (hG2 _ q)) hcap)
                  (argRel_mono hG3 hlo) (trel_singleton_inv hxhi)
                  (hk.weaken (fun _ q => hG3 _ (hG2 _ (hG1 _ q)))
                    (fun _ q => hD3 _ (hD2 _ (hD1 _ q)))))
              (hret.weaken (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))))
          (hret.weaken hG1 hD1)) hret)
    -- let_, if_, switch_, match_, matchNull
    (fun ihe ihb => fun hc hk hret =>
      ihe hc (fun hG1 hD1 hx =>
        ihb _ _ ((hc.weaken hG1 hD1).pushVar hx) (hk.weaken hG1 hD1) (hret.weaken hG1 hD1)) hret)
    (fun ihc iht ihe => fun hc hk hret =>
      withJoin_wf hk fun _ _ =>
        let hc' := hc.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        let hret' : ContWf _ _ _ _ _ :=
          hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        ihc hc' (fun hG1 hD1 hb =>
          .jnz (trel_singleton_inv hb)
            (iht (hc'.weaken hG1 hD1) (fun _ hD2 hv => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hv)
              (hret'.weaken hG1 hD1))
            (ihe (hc'.weaken hG1 hD1) (fun _ hD2 hv => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hv)
              (hret'.weaken hG1 hD1))) hret')
    (fun ihs ihcs => fun hc hk hret =>
      withJoin_wf hk fun _ _ =>
        let hc' := hc.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        let hret' : ContWf _ _ _ _ _ :=
          hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        ihs hc' (fun hG1 hD1 hv =>
          ihcs (hc'.weaken hG1 hD1) hv (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
            (hret'.weaken hG1 hD1)) hret')
    (fun ihs ihas => fun hc hk hret =>
      withJoin_wf hk fun _ _ =>
        let hc' := hc.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        let hret' : ContWf _ _ _ _ _ :=
          hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        ihs hc' (fun hG1 hD1 hv =>
          ihas (hc'.weaken hG1 hD1) hv (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
            (hret'.weaken hG1 hD1)) hret')
    (fun ihs ihn ihp => fun hc hk hret =>
      withJoin_wf hk fun _ _ =>
        let hc' := hc.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        let hret' : ContWf _ _ _ _ _ :=
          hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q)
        ihs hc' (fun {G1 D1} {v1 v2} hG1 hD1 hv => by
          rcases v1 with ⟨_, ⟨⟩⟩; rcases v2 with ⟨_, ⟨⟩⟩
          let ha := trel_singleton_inv hv
          exact letOp2_wf (.cmp .eq qi64) ha (.imm 0#64) fun _ _ =>
            .jnz (.var List.mem_cons_self)
              (ihn (hc'.weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q)) hD1)
                (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
                (hret'.weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q)) hD1))
              (ihp _ _
                ((hc'.weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q)) hD1).pushVar
                  (.cons (argRel_mono (fun _ q => List.mem_cons_of_mem _ q) ha) .nil))
                (fun _ hD2 hr => .jump (hD2 _ (hD1 _ List.mem_cons_self)) hr)
                (hret'.weaken (fun _ q => List.mem_cons_of_mem _ (hG1 _ q)) hD1))) hret')
    -- block, loop, jump, ret, abort, absurd, defer_, call
    (fun ihb => fun hc hk hret =>
      .group
        (fun _ _ =>
          .cons (fun xs₁ xs₂ =>
            hk (fun _ q => List.mem_append_right _ q) (fun _ q => List.mem_cons_of_mem _ q)
              (trel_tupVarsToArgs xs₁ xs₂)) .nil)
        (fun (j₁, ()) (j₂, ()) =>
          ihb ⟨_, j₁⟩ ⟨_, j₂⟩ (hc.pushLbl j₁ j₂)
            (fun _ hD hr => .jump (hD _ List.mem_cons_self) hr)
            (hret.weaken (fun _ q => q) (fun _ q => List.mem_cons_of_mem _ q))))
    (fun ihi ihb => compileLoop_wf ihi ihb)
    (fun hm ihe => fun hc _ hret =>
      ihe hc (fun hG1 hD1 hv => by
        rw [hc.2.2.2.length_eq, (hc.2.1 _ hm).1]
        exact unwindT_wf (deferWfList_weaken hc.2.2.2 hG1 hD1)
          (.jump (hD1 _ (hc.2.1 _ hm).2) hv)) hret)
    (fun ihe => fun hc _ hret =>
      ihe hc (fun hG1 hD1 hrv => by
        rw [hc.2.2.2.length_eq]
        exact unwindT_wf (deferWfList_weaken hc.2.2.2 hG1 hD1) (hret hG1 hD1 hrv)) hret)
    (fun r => fun _ _ _ => emitAbort_wf r)
    (fun ihe => fun hc _ hret => ihe hc (fun _ _ _ => .hlt) hret)
    (fun _ _ ihc ihb => fun hc hk hret =>
      let hdwf : DeferWf _ _
          (fun next => withJoinUnit next fun jAfter =>
            compileExpr [] (fun _ => jAfter) (fun _ => .hlt) _)
          (fun next => withJoinUnit next fun jAfter =>
            compileExpr [] (fun _ => jAfter) (fun _ => .hlt) _) :=
        fun hG' _ he =>
          withJoinUnit_wf he fun _ _ =>
            ihc ⟨fun p hp => TRel.argRel_weaken hG' (hc.1 p hp),
                (fun _ hp => nomatch hp), hc.2.2.1, .nil⟩
              (fun _ hD'' _ => .jump (hD'' _ List.mem_cons_self) .nil)
              (fun _ _ _ => .hlt)
      ihb ⟨hc.1, hc.2.1, hc.2.2.1, .cons hdwf hc.2.2.2⟩
        (fun hG' hD' hv => hdwf hG' hD' (hk hG' hD' hv)) hret)
    (fun hm ihes => fun hc hk hret =>
      ihes hc (fun hG1 hD1 hargs => by
        have hf := hc.2.2.1 _ hm
        dsimp only at hf
        rw [hf]
        exact unwindIfNeverT_wf _ (deferWfList_weaken hc.2.2.2 hG1 hD1)
          (.call _ (trel_joinArgTup hargs) fun xs₁ xs₂ =>
            hk (fun _ q => List.mem_append_right _ (hG1 _ q)) hD1
              (trel_tupVarsToArgs xs₁ xs₂))) hret)
    -- ExprList: nil, cons
    (show ∀ {retTy Gv Gl Gf}, @ExprListCompileWf V₁ V₂ L₁ L₂ rs retTy [] Gv Gl Gf .nil .nil from
      fun _ hk _ => hk (fun _ q => q) (fun _ q => q) .nil)
    (fun ihh iht => fun hc hk hret =>
      ihh hc (fun hG1 hD1 hv =>
        iht (hc.weaken hG1 hD1)
          (fun hG2 hD2 hvs =>
            hk (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))
              (.cons (TRel.argRel_weaken hG2 hv) hvs))
          (hret.weaken hG1 hD1)) hret)
    -- ExprFields: nil, cons
    (show ∀ {retTy Gv Gl Gf}, @ExprFieldsCompileWf V₁ V₂ L₁ L₂ rs retTy [] Gv Gl Gf .nil .nil from
      fun _ hk _ => hk (fun _ q => q) (fun _ q => q) .nil)
    (fun ihh iht => fun hc hk hret =>
      ihh hc (fun hG1 hD1 hv =>
        iht (hc.weaken hG1 hD1)
          (fun hG2 hD2 hvs =>
            hk (fun _ q => hG2 _ (hG1 _ q)) (fun _ q => hD2 _ (hD1 _ q))
              (trel_tupAppend (TRel.argRel_weaken hG2 hv) hvs))
          (hret.weaken hG1 hD1)) hret)
    -- MatchArms: nil, cons
    (show ∀ {retTy resTy Gv Gl Gf},
        @MatchArmsCompileWf V₁ V₂ L₁ L₂ rs retTy resTy [] Gv Gl Gf .nil .nil from
      fun _ _ _ _ => .hlt)
    (fun iha ihr => compileMatchArmsCons_wf iha ihr)
    -- SwitchCases: default, case
    (fun ihb => fun hc _ hk hret => ihb hc hk hret)
    (fun pat ihb ihr => fun hc hv hk hret =>
      withJoinBool2_wf (ihb hc hk hret) (ihr hc hv hk hret) fun _ _ _ _ =>
        emitEqBranch_wf _ pat hv
          (.jump List.mem_cons_self .nil)
          (.jump (List.mem_cons_of_mem _ List.mem_cons_self) .nil))

private theorem compileExpr_wf {retTy t : HareTy}
    {Gv : VarCtx (HVar V₁) (HVar V₂)} {Gl : LblCtx (HLabel L₁) (HLabel L₂)} {Gf : FnCtx HFn HFn}
    {e₁ : Expr (HVar V₁) (HLabel L₁) HFn retTy t}
    {e₂ : Expr (HVar V₂) (HLabel L₂) HFn retTy t}
    (he : Expr.Wf Gv Gl Gf e₁ e₂)
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂}
    {cds₁ : List (QExpr V₁ L₁ rs → QExpr V₁ L₁ rs)}
    {cds₂ : List (QExpr V₂ L₂ rs → QExpr V₂ L₂ rs)}
    {k₁ : HVar V₁ t → QExpr V₁ L₁ rs} {k₂ : HVar V₂ t → QExpr V₂ L₂ rs}
    {retK₁ : HVar V₁ retTy → QExpr V₁ L₁ rs} {retK₂ : HVar V₂ retTy → QExpr V₂ L₂ rs}
    (hGv : ∀ p ∈ Gv, TRel (ArgRel G) p.2.1 p.2.2)
    (hGl : ∀ p ∈ Gl, p.2.1.depth = p.2.2.depth ∧ ⟨p.1.toQbeTys, p.2.1.lbl, p.2.2.lbl⟩ ∈ D)
    (hGf : ∀ p ∈ Gf, p.2.1 = p.2.2)
    (hcds : ListRel (DeferWf G D) cds₁ cds₂)
    (hk : ContWf G D t k₁ k₂)
    (hret : ContWf G D retTy retK₁ retK₂) :
    LeanQbe.T.Wf G D (compileExpr cds₁ k₁ retK₁ e₁) (compileExpr cds₂ k₂ retK₂ e₂) :=
  (compileExpr_wf_bundle.1 he) ⟨hGv, hGl, hGf, hcds⟩ hk hret

theorem compileFuncBody_wf {r : HareTy}
    {Gv : VarCtx (HVar V₁) (HVar V₂)} {Gf : FnCtx HFn HFn}
    {e₁ : Expr (HVar V₁) (HLabel L₁) HFn r r}
    {e₂ : Expr (HVar V₂) (HLabel L₂) HFn r r}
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
private theorem Func.toFunc_wf {as : List HareTy} {r : HareTy} {f : Func as r} (hwf : f.Wf) :
    LeanQbe.T.Func.Wf f.toFunc := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have hargs := trel_splitArgTup as (trel_tupVarsToArgs (G := []) xs₁ xs₂)
  rw [List.append_nil] at hargs
  exact compileFuncBody_wf
    (hwf (HVar V₁) (HVar V₂) (HLabel L₁) (HLabel L₂) HFn HFn _ _)
    (trel_zip_all hargs) (fun _ hp => nomatch hp)

/-- Every well-formed Hare `Func` compiles to a well-formed `LeanQbe.T.Fn`. -/
theorem Func.toFn_wf {as : List HareTy} {r : HareTy} {f : Func as r} (name : Sym)
    (hwf : f.Wf) : (f.toFn name).Wf :=
  Func.toFunc_wf hwf

private theorem zip_self_eq {α : Type} {f : α → Type} :
    ∀ {xs : List α} (v : Tup f xs), ∀ p ∈ Tup.zip v v, p.2.1 = p.2.2
  | [], (), _, hp => nomatch hp
  | _ :: _, (_, vs), p, hp => by
      cases hp with
      | head => rfl
      | tail _ hp' => exact zip_self_eq vs p hp'

private theorem fnBodies_fnBody_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {sigs : List FnSig} {Gf : FnCtx HFn HFn}
    {bs₁ : FnBodies (HVar V₁) (HLabel L₁) HFn sigs}
    {bs₂ : FnBodies (HVar V₂) (HLabel L₂) HFn sigs}
    (hwf : FnBodies.Wf Gf bs₁ bs₂) (hGf : ∀ p ∈ Gf, p.2.1 = p.2.2)
    (as : List HareTy) (r : HareTy)
    (xs₁ : Tup V₁ (HareTy.toQbeTysList as)) (xs₂ : Tup V₂ (HareTy.toQbeTysList as)) :
    ∀ (idx : Nat),
      LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
        (FnBodies.fnBody as r xs₁ idx bs₁)
        (FnBodies.fnBody as r xs₂ idx bs₂) := by
  induction hwf with
  | nil => intro _; exact .hlt
  | @cons as' r' _ _ _ _ _ _ hb _ ih =>
      intro idx
      cases idx with
      | zero =>
          dsimp only [FnBodies.fnBody]
          by_cases h : as' = as ∧ r' = r
          · rw [dite_eq_left h, dite_eq_left h]
            rcases h with ⟨rfl, rfl⟩
            have hargs := trel_splitArgTup _ (trel_tupVarsToArgs (G := []) xs₁ xs₂)
            rw [List.append_nil] at hargs
            exact compileFuncBody_wf (hb _ _) (trel_zip_all hargs) hGf
          · rw [dite_eq_right h, dite_eq_right h]
            exact .hlt
      | succ k =>
          exact ih hGf k

private theorem module_fnBody_wf {exports : List FnSig}
    {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type}
    {Gf : FnCtx HFn HFn}
    {m₁ : Module (HVar V₁) (HLabel L₁) HFn exports}
    {m₂ : Module (HVar V₂) (HLabel L₂) HFn exports}
    (hwf : Module.Wf Gf m₁ m₂)
    (as : List HareTy) (r : HareTy)
    (xs₁ : Tup V₁ (HareTy.toQbeTysList as)) (xs₂ : Tup V₂ (HareTy.toQbeTysList as)) (i : Nat) :
    (∀ p ∈ Gf, p.2.1 = p.2.2) →
    ∀ (j : Nat) (seen : List Sym),
      LeanQbe.T.Wf (Tup.zip xs₁ xs₂) ([] : Ctx L₁ L₂)
        (Module.fnBody as r xs₁ i j seen m₁)
        (Module.fnBody as r xs₂ i j seen m₂) := by
  induction hwf with
  | export_ _ => intro _ _ _; exact .hlt
  | @letFn as' r' _ name _ _ _ _ hb _ ihk =>
      intro hGf j seen
      dsimp only [Module.fnBody]
      by_cases hji : j = i
      · rw [ite_eq_left hji, ite_eq_left hji]
        by_cases h : as' = as ∧ r' = r
        · rw [dite_eq_left h, dite_eq_left h]
          rcases h with ⟨rfl, rfl⟩
          have hargs := trel_splitArgTup _ (trel_tupVarsToArgs (G := []) xs₁ xs₂)
          rw [List.append_nil] at hargs
          exact compileFuncBody_wf (hb _ _) (trel_zip_all hargs) hGf
        · rw [dite_eq_right h, dite_eq_right h]
          exact .hlt
      · rw [ite_eq_right hji, ite_eq_right hji]
        let sym := freshSym seen name
        exact ihk sym sym
          (fun p hp => by cases hp with | head => rfl | tail _ hp' => exact hGf p hp')
          (j + 1) (sym :: seen)
  | @letMutRec sigs _ names _ _ _ _ hbs _ ihk =>
      intro hGf j seen
      dsimp only [Module.fnBody]
      let syms := (allocGroupSyms seen names).1
      have hGf' : ∀ p ∈ (Tup.zip syms syms ++ _), p.2.1 = p.2.2 := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · exact zip_self_eq syms p h1
        · exact hGf p h2
      by_cases hrange : j ≤ i ∧ i < j + sigs.length
      · rw [ite_eq_left hrange, ite_eq_left hrange]
        exact fnBodies_fnBody_wf (hbs syms syms) hGf' as r xs₁ xs₂ (i - j)
      · rw [ite_eq_right hrange, ite_eq_right hrange]
        exact ihk syms syms hGf' (j + sigs.length) _

/-- Every compiled function in `M.toT` is well-formed (`LeanQbe.T.Fn.Wf`). -/
theorem ClosedModule.toT_fns_wf {exports : List FnSig} {M : ClosedModule exports} (hwf : M.Wf) :
    ∀ fn ∈ M.toT.fns, fn.Wf := by
  intro fn hfn
  obtain ⟨⟨⟨_, as, r⟩, i⟩, _, rfl⟩ := List.mem_map.mp hfn
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  exact module_fnBody_wf
    (hwf (HVar V₁) (HVar V₂) (HLabel L₁) (HLabel L₂) HFn HFn)
    as r xs₁ xs₂ i (fun _ hp => nomatch hp) 0 [hareAbortSym]

end

end LeanQbe.T.Frontend.Hare
