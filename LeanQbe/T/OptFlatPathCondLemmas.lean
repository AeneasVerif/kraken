/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.OptFlatPathCond
import LeanQbe.T.OptFlatSimKit
import LeanQbe.T.CondThreadOptLemmas5

/-!
# `OptFlatPathCondLemmas`: Simulation & Equivalence Proofs for `OptFlatPathCond`

Proves exact `TFlat` structural parity (`pathCondOptFlat_eq`), `denoteFunc` congruence
(`denoteFunc_pathCondOptFlat`), and `wfCheck` preservation (`pathCondOptFlat_wfCheck`) for both
`pathCondCoreFlat` (via `OptFlatSimKit.sweepKLSim_mutual`) and the two-sweep cross-block
`crossOptOnceFlat` / `pathCondOptFlat` pipeline (via `OptFlatSimKit.relSim_mutual`).
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace OptFlatPathCond

open CondThreadOpt OptFlatPlanKit OptFlatSimKit

/-! ## 0. Definitional Unfolding & Match Congruence Helpers -/

private theorem congrArg₂ {α β γ : Sort _} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem denote_let_some {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {op : Op K ts} {k : TFlat rs} {vs : List ((t : Ty) × V t)}
    {ls : List ((ts : List Ty) × L ts)} {args' : Tup (Arg V) op.sig}
    (h : denoteArgs vs op.args = some args') :
    denote V L (.let_ op k) vs ls =
      .let_ ⟨op.code, args'⟩ fun xs => denote V L k (pushTup xs vs) ls := by
  change (match denoteArgs vs op.args with | some _ => _ | none => Expr.hlt) = _; rw [h]

private theorem denote_load_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    {a : Arg K i64} {k : TFlat rs} {vs : List ((t : Ty) × V t)}
    {ls : List ((ts : List Ty) × L ts)} {a' : Arg V i64} (h : denoteArg vs a = some a') :
    denote V L (.load t a k) vs ls = .load t a' fun v => denote V L k (⟨t, v⟩ :: vs) ls := by
  change (match denoteArg vs a with | some _ => _ | none => Expr.hlt) = _; rw [h]

private theorem denote_store_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} {t : Ty}
    {v : Arg K t} {a : Arg K i64} {k : TFlat rs} {vs : List ((t : Ty) × V t)}
    {ls : List ((ts : List Ty) × L ts)} {v' : Arg V t} {a' : Arg V i64}
    (hv : denoteArg vs v = some v') (ha : denoteArg vs a = some a') :
    denote V L (.store v a k) vs ls = .store v' a' (denote V L k vs ls) := by
  change (match denoteArg vs v, denoteArg vs a with | some _, some _ => _ | _, _ => Expr.hlt) = _
  rw [hv, ha]

private theorem denote_call_some {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {f : Sym} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs}
    {vs : List ((t : Ty) × V t)}
    {ls : List ((ts : List Ty) × L ts)} {args' : Tup (Arg V) as}
    (h : denoteArgs vs args = some args') :
    denote V L (.call f bs (hint := hint) args k) vs ls =
      .call f (bs := bs) (hint := hint) args' fun xs => denote V L k (pushTup xs vs) ls := by
  change (match denoteArgs vs args with | some _ => _ | none => Expr.hlt) = _; rw [h]

private theorem denote_callTable_some {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {tbl : CallTable} {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs}
    {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}
    {idx' : Arg V i32} {args' : Tup (Arg V) as}
    (hi : denoteArg vs idx = some idx') (ha : denoteArgs vs args = some args') :
    denote V L (.callTable tbl bs idx args k) vs ls =
      .callTable tbl (bs := bs) idx' args' fun xs => denote V L k (pushTup xs vs) ls := by
  change (match denoteArg vs idx, denoteArgs vs args with
    | some _, some _ => _ | _, _ => Expr.hlt) = _
  rw [hi, ha]

private theorem denote_callInd_some {V : Ty → Type} {L : List Ty → Type} {rs as bs : List Ty}
    {fn : Arg K i64} {args : Tup (Arg K) as} {k : TFlat rs}
    {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}
    {fn' : Arg V i64} {args' : Tup (Arg V) as}
    (hf : denoteArg vs fn = some fn') (ha : denoteArgs vs args = some args') :
    denote V L (.callInd fn bs args k) vs ls =
      .callInd (bs := bs) fn' args' fun xs => denote V L k (pushTup xs vs) ls := by
  change (match denoteArg vs fn, denoteArgs vs args with
    | some _, some _ => _ | _, _ => Expr.hlt) = _
  rw [hf, ha]

private theorem denote_jnz_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {c : Arg K .bool} {t e : TFlat rs} {vs : List ((t : Ty) × V t)}
    {ls : List ((ts : List Ty) × L ts)} {c' : Arg V .bool} (h : denoteArg vs c = some c') :
    denote V L (.jnz c t e) vs ls = .jnz c' (denote V L t vs ls) (denote V L e vs ls) := by
  change (match denoteArg vs c with | some _ => _ | none => Expr.hlt) = _; rw [h]

private theorem denote_jump_some {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty} {j : Nat}
    {args : Tup (Arg K) ts} {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}
    {j' : L ts} {args' : Tup (Arg V) ts}
    (hj : lookupL ls ts j = some j') (ha : denoteArgs vs args = some args') :
    denote V L (rs := rs) (.jump (ts := ts) j args) vs ls = .jump j' args' := by
  change (match lookupL ls ts j, denoteArgs vs args with
    | some _, some _ => _ | _, _ => Expr.hlt) = _
  rw [hj, ha]

private theorem denote_ret_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {vs' : Tup (Arg K) rs} {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}
    {vs'' : Tup (Arg V) rs} (h : denoteArgs vs vs' = some vs'') :
    denote V L (.ret vs') vs ls = .ret vs'' := by
  change (match denoteArgs vs vs' with | some _ => _ | none => Expr.hlt) = _; rw [h]

private theorem denote_exit_some {V : Ty → Type} {L : List Ty → Type} {rs as : List Ty} {f : Sym}
    {args : Tup (Arg K) as} {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}
    {args' : Tup (Arg V) as} (h : denoteArgs vs args = some args') :
    denote V L (rs := rs) (.exit f args) vs ls = .exit f args' := by
  change (match denoteArgs vs args with | some _ => _ | none => Expr.hlt) = _; rw [h]

private theorem pathCondOpt_let_elim {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {next : Nat} {facts : List BoolFact} {op : Op (PVal V) ts}
    {k : Tup (PVal V) ts → Expr (PVal V) L rs} {res : Tup (PVal V) ts}
    (h : pcStep op facts next = .elim res) :
    CondThreadOpt.pathCondOpt next facts (.let_ op k) =
      CondThreadOpt.pathCondOpt next facts (k res) := by
  delta CondThreadOpt.pathCondOpt; dsimp only [Expr.brecOn, CondThreadOpt.pathCondOpt._f]; rw [h]

private theorem pathCondOpt_let_emit {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {next : Nat} {facts : List BoolFact} {op : Op (PVal V) ts}
    {k : Tup (PVal V) ts → Expr (PVal V) L rs} {op' : Op V ts}
    {wrap : Tup V ts → Tup (PVal V) ts} (h : pcStep op facts next = .emit op' wrap) :
    CondThreadOpt.pathCondOpt next facts (.let_ op k) =
      .let_ op' fun xs => CondThreadOpt.pathCondOpt (next + ts.length) facts (k (wrap xs)) := by
  delta CondThreadOpt.pathCondOpt; dsimp only [Expr.brecOn, CondThreadOpt.pathCondOpt._f]; rw [h]

private theorem pathCondOpt_jnz_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {c : Arg (PVal V) .bool} {t e : Expr (PVal V) L rs}
    {b : Bool} (h : resolveBool? facts c = some b) :
    CondThreadOpt.pathCondOpt next facts (.jnz c t e) =
      if b then CondThreadOpt.pathCondOpt next facts t
      else CondThreadOpt.pathCondOpt next facts e := by
  delta CondThreadOpt.pathCondOpt; dsimp only [Expr.brecOn, CondThreadOpt.pathCondOpt._f]
  rw [h]; cases b <;> rfl

private theorem pathCondOpt_jnz_none {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {c : Arg (PVal V) .bool} {t e : Expr (PVal V) L rs}
    (h : resolveBool? facts c = none) :
    CondThreadOpt.pathCondOpt next facts (.jnz c t e) =
      .jnz (pOut c) (CondThreadOpt.pathCondOpt next (pushFacts (pInfo c).tf facts) t)
        (CondThreadOpt.pathCondOpt next (pushFacts (pInfo c).ff facts) e) := by
  delta CondThreadOpt.pathCondOpt; dsimp only [Expr.brecOn, CondThreadOpt.pathCondOpt._f]; rw [h]

private theorem validateCrossTail_let_elim {W : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {next : Nat} {facts : List BoolFact} {op : Op (PVal (CTOptV W)) ts}
    {k : Tup (PVal (CTOptV W)) ts → Expr (PVal (CTOptV W)) (CrossLabel W L rs) rs}
    {res : Tup (PVal (CTOptV W)) ts} (h : pcStep op facts next = .elim res) :
    validateCrossTail next facts (.let_ op k) = validateCrossTail next facts (k res) := by
  delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h]

private theorem validateCrossTail_let_emit {W : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {next : Nat} {facts : List BoolFact} {op : Op (PVal (CTOptV W)) ts}
    {k : Tup (PVal (CTOptV W)) ts → Expr (PVal (CTOptV W)) (CrossLabel W L rs) rs}
    {op' : Op (CTOptV W) ts} {wrap : Tup (CTOptV W) ts → Tup (PVal (CTOptV W)) ts}
    (h : pcStep op facts next = .emit op' wrap) :
    validateCrossTail next facts (.let_ op k) =
      validateCrossTail (next + ts.length) facts (k (wrap (noneOptTup ts))) := by
  delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]; rw [h]

private theorem rewriteCrossTail_let_elim {V : Ty → Type} {L : List Ty → Type} {rs ts : List Ty}
    {next : Nat} {facts : List BoolFact} {op : Op (PVal (CTOptV V)) ts}
    {k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {res : Tup (PVal (CTOptV V)) ts} (h : pcStep op facts next = .elim res) :
    rewriteCrossTail next facts (.let_ op k) = rewriteCrossTail next facts (k res) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]

private theorem rewriteCrossTail_let_emit_some {V : Ty → Type} {L : List Ty → Type}
    {rs ts : List Ty} {next : Nat} {facts : List BoolFact} {op : Op (PVal (CTOptV V)) ts}
    {k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {op' : Op (CTOptV V) ts} {wrap : Tup (CTOptV V) ts → Tup (PVal (CTOptV V)) ts}
    {rop' : Op V ts} (h : pcStep op facts next = .emit op' wrap) (hr : toRealOp? op' = some rop') :
    rewriteCrossTail next facts (.let_ op k) =
      .let_ rop' fun xs => rewriteCrossTail (next + ts.length) facts (k (wrap (toOptTup xs))) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]; dsimp only; rw [hr]

private theorem rewriteCrossTail_let_emit_none {V : Ty → Type} {L : List Ty → Type}
    {rs ts : List Ty} {next : Nat} {facts : List BoolFact} {op : Op (PVal (CTOptV V)) ts}
    {k : Tup (PVal (CTOptV V)) ts → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {op' : Op (CTOptV V) ts} {wrap : Tup (CTOptV V) ts → Tup (PVal (CTOptV V)) ts}
    (h : pcStep op facts next = .emit op' wrap) (hr : toRealOp? op' = none) :
    rewriteCrossTail next facts (.let_ op k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]; dsimp only; rw [hr]

private theorem rewriteCrossTail_load_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {t : Ty} {a : Arg (PVal (CTOptV V)) i64}
    {k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs} {ra : Arg V i64}
    (h : toRealArg? (pOut a) = some ra) :
    rewriteCrossTail next facts (.load t a k) =
      .load t ra fun v => rewriteCrossTail (next + 1) facts (k (PVal.fresh t (some v) next)) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]

private theorem rewriteCrossTail_load_none {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {t : Ty} {a : Arg (PVal (CTOptV V)) i64}
    {k : PVal (CTOptV V) t → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (h : toRealArg? (pOut a) = none) :
    rewriteCrossTail next facts (.load t a k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]

private theorem rewriteCrossTail_store_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {t : Ty} {v : Arg (PVal (CTOptV V)) t}
    {a : Arg (PVal (CTOptV V)) i64} {k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {rv : Arg V t} {ra : Arg V i64}
    (hv : toRealArg? (pOut v) = some rv) (ha : toRealArg? (pOut a) = some ra) :
    rewriteCrossTail next facts (.store v a k) = .store rv ra (rewriteCrossTail next facts k) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hv, ha]

private theorem rewriteCrossTail_store_noneL {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {t : Ty} {v : Arg (PVal (CTOptV V)) t}
    {a : Arg (PVal (CTOptV V)) i64} {k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (hv : toRealArg? (pOut v) = none) :
    rewriteCrossTail next facts (.store v a k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hv]

private theorem rewriteCrossTail_store_noneR {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {t : Ty} {v : Arg (PVal (CTOptV V)) t}
    {a : Arg (PVal (CTOptV V)) i64} {k : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (ha : toRealArg? (pOut a) = none) :
    rewriteCrossTail next facts (.store v a k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]
  rw [ha]; cases toRealArg? (pOut v) <;> rfl

private theorem rewriteCrossTail_call_some {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact} {f : Sym} {hint : InlineHint}
    {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {rargs : Tup (Arg V) as} (h : toRealArgs? (tupPOut args) = some rargs) :
    rewriteCrossTail next facts (.call f (hint := hint) args k) =
      .call f (hint := hint) rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next)) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]

private theorem rewriteCrossTail_call_none {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact} {f : Sym} {hint : InlineHint}
    {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (h : toRealArgs? (tupPOut args) = none) :
    rewriteCrossTail next facts (.call f (hint := hint) args k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]

private theorem rewriteCrossTail_callTable_some {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact} {tbl : CallTable}
    {idx : Arg (PVal (CTOptV V)) i32} {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {ridx : Arg V i32} {rargs : Tup (Arg V) as}
    (hi : toRealArg? (pOut idx) = some ridx) (ha : toRealArgs? (tupPOut args) = some rargs) :
    rewriteCrossTail next facts (.callTable tbl idx args k) =
      .callTable tbl ridx rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next)) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hi, ha]

private theorem rewriteCrossTail_callTable_noneL {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact} {tbl : CallTable}
    {idx : Arg (PVal (CTOptV V)) i32} {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (hi : toRealArg? (pOut idx) = none) :
    rewriteCrossTail next facts (.callTable tbl idx args k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hi]

private theorem rewriteCrossTail_callTable_noneR {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact} {tbl : CallTable}
    {idx : Arg (PVal (CTOptV V)) i32} {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (ha : toRealArgs? (tupPOut args) = none) :
    rewriteCrossTail next facts (.callTable tbl idx args k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]
  rw [ha]; cases toRealArg? (pOut idx) <;> rfl

private theorem rewriteCrossTail_callInd_some {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact}
    {fn : Arg (PVal (CTOptV V)) i64} {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    {rfn : Arg V i64} {rargs : Tup (Arg V) as}
    (hf : toRealArg? (pOut fn) = some rfn) (ha : toRealArgs? (tupPOut args) = some rargs) :
    rewriteCrossTail next facts (.callInd fn args k) =
      .callInd rfn rargs fun xs =>
        rewriteCrossTail (next + bs.length) facts (k (freshOptPVals bs xs next)) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hf, ha]

private theorem rewriteCrossTail_callInd_noneL {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact}
    {fn : Arg (PVal (CTOptV V)) i64} {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (hf : toRealArg? (pOut fn) = none) :
    rewriteCrossTail next facts (.callInd fn args k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [hf]

private theorem rewriteCrossTail_callInd_noneR {V : Ty → Type} {L : List Ty → Type}
    {rs as bs : List Ty} {next : Nat} {facts : List BoolFact}
    {fn : Arg (PVal (CTOptV V)) i64} {args : Tup (Arg (PVal (CTOptV V))) as}
    {k : Tup (PVal (CTOptV V)) bs → Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (ha : toRealArgs? (tupPOut args) = none) :
    rewriteCrossTail next facts (.callInd fn args k) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]
  rw [ha]; cases toRealArg? (pOut fn) <;> rfl

private theorem rewriteCrossTail_jnz_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {c : Arg (PVal (CTOptV V)) .bool}
    {t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs} {b : Bool}
    (h : resolveBool? facts c = some b) :
    rewriteCrossTail next facts (.jnz c t e) =
      if b then rewriteCrossTail next facts t else rewriteCrossTail next facts e := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]; rw [h]; cases b <;> rfl

private theorem rewriteCrossTail_jnz_none_some {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {c : Arg (PVal (CTOptV V)) .bool}
    {t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs} {rc : Arg V .bool}
    (hb : resolveBool? facts c = none) (hr : toRealArg? (pOut c) = some rc) :
    rewriteCrossTail next facts (.jnz c t e) =
      .jnz rc (rewriteCrossTail next (pushFacts (pInfo c).tf facts) t)
        (rewriteCrossTail next (pushFacts (pInfo c).ff facts) e) := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]
  rw [hb]; dsimp only; rw [hr]

private theorem rewriteCrossTail_jnz_none_none {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {next : Nat} {facts : List BoolFact} {c : Arg (PVal (CTOptV V)) .bool}
    {t e : Expr (PVal (CTOptV V)) (CrossLabel V L rs) rs}
    (hb : resolveBool? facts c = none) (hr : toRealArg? (pOut c) = none) :
    rewriteCrossTail next facts (.jnz c t e) = .hlt := by
  delta rewriteCrossTail; dsimp only [Expr.brecOn, rewriteCrossTail._f]
  rw [hb]; dsimp only; rw [hr]

private theorem resolveBool_match_congr {α : Type} (o : Option Bool)
    {t₁ t₂ f₁ f₂ n₁ n₂ : α} (ht : t₁ = t₂) (hf : f₁ = f₂) (hn : n₁ = n₂) :
    (match o with | some true => t₁ | some false => f₁ | none => n₁) =
    (match o with | some true => t₂ | some false => f₂ | none => n₂) := by
  cases o with
  | none => exact hn
  | some b => cases b with | true => exact ht | false => exact hf

/-! ## 1. `pathCondCoreFlat` Equivalence -/

private theorem tupPOut_eq :
    {ts : List Ty} → (args : Tup (Arg (PVal K)) ts) → tupPOut args = mapArgTup pOut args
  | [], () => rfl
  | _ :: _, (_, as) => congrArg (_, ·) (tupPOut_eq as)

private abbrev pathCondSpec : SweepSim pathCondSweep where
  mkW t _ o := PVal.fresh t o o
  bindSingle {t} d v := PVal.fresh t v d
  bindTup ts d xs := freshPVals ts xs d
  mkW_eq _ _ _ := rfl
  bindSingle_eq _ _ _ := rfl
  bindTup_eq :=
    tupFreshWith_self_eq_mkFreshTup (fun {t} x n => PVal.fresh t x n) _ (fun _ _ _ => rfl)
  freshTup_eq _ _ := rfl
  outArgs _ args := tupPOut args
  outArgs_eq _ {_} args := tupPOut_eq args
  phoasE facts d e := CondThreadOpt.pathCondOpt d facts e
  phoasB facts d b := CondThreadOpt.pathCondOptB d facts b
  hlt_p _ _ := rfl
  ret_p _ _ _ := rfl
  exit_p _ _ _ _ := rfl
  jump_p _ _ _ _ := rfl
  store_p _ _ _ _ _ := rfl
  roAddr_p _ _ _ _ := rfl
  fnAddr_p _ _ _ _ := rfl
  load_p _ _ _ _ _ := rfl
  call_p _ _ _ _ _ := rfl
  callTable_p _ _ _ _ _ _ := rfl
  callInd_p _ _ _ _ _ := rfl
  stackalloc_p _ _ _ _ _ _ := rfl
  group_p _ _ _ _ := rfl
  nil_p _ _ := rfl
  cons_p _ _ _ _ := rfl

private theorem pathCondCoreFlatAux_both :
    (∀ {rs : List Ty} (tf : TFlat rs) {Γ Δ vs ls inD outD inE} (facts : List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tf.wfCheck Γ Δ = true →
      toTFlat (CondThreadOpt.pathCondOpt outD facts (denote (PVal K) KL tf vs ls))
          outD ls.length =
        pathCondSweep.run tf inD inE outD facts) ∧
    (∀ {rs : List Ty} {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inE} (facts : List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → CtxLevels ls →
      TrieCtxMatch inD inE vs → tb.wfCheck Γ Δ = true →
      toTBlocks (CondThreadOpt.pathCondOptB outD facts (denoteB (PVal K) KL tb vs ls))
          outD ls.length =
        pathCondSweep.runB tb inD inE outD facts) := by
  refine sweepKLSim_mutual pathCondSpec ?_ ?_
  · intro rs ts facts op k Γ Δ vs ls inD outD inE hΓ _ _ hm hargs hk ih
    rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hm op.args hargs)]
    dsimp only [pathCondSpec, SweepKL.run, pathCondSweep]
    cases hst : pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
    | elim res =>
      rw [pathCondOpt_let_elim hst]
      exact ih facts (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk
    | emit op' wrap =>
      rw [pathCondOpt_let_emit hst]
      exact congrArg (TFlat.let_ _)
        (ih facts (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hm _) hk)
  · intro rs facts c t e Γ Δ vs ls inD outD inE hΓ _ _ hm hc ht he iht ihe
    rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hm c hc)]
    dsimp only [pathCondSpec, SweepKL.run, pathCondSweep]
    cases hrb : resolveBool? facts (resolveEnvArg inD inE c) with
    | some b =>
      rw [pathCondOpt_jnz_some hrb]
      cases b with
      | true => exact iht facts ht
      | false => exact ihe facts he
    | none =>
      rw [pathCondOpt_jnz_none hrb]
      exact congrArg₂ (TFlat.jnz _) (iht _ ht) (ihe _ he)

private theorem pathCondCoreFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    pathCondCoreFlat as tf = reifyFunc (Func.pathCondOptCore (denoteFunc (as := as) tf)) :=
  (pathCondCoreFlatAux_both.1 tf [] (CtxTypes.push _ .nil) .nil CtxLevels.nil
    (trieCtxMatch_initEnv (fun {t} x n => PVal.fresh t x n) as) hwf).symm

/-! ## 2. Cross-Block Target & Label Relations -/

private theorem orel_isSome {α β : Type} {R : α → β → Prop} :
    {o₁ : Option α} → {o₂ : Option β} → ORel R o₁ o₂ → o₁.isSome = o₂.isSome
  | none, none, _ => rfl
  | some _, some _, _ => rfl

private def CrossTargetValidMatch {L : List Ty → Type} {ts : List Ty}
    (tgt : CrossTargetFlat ts) (j : CrossTarget L ts) : Prop :=
  tgt.baseD = j.baseD ∧ tgt.reqFacts = j.reqFacts

private def CrossTargetRealMatch {ts : List Ty}
    (tgt : CrossTargetFlat ts) (j : CrossTarget KL ts) : Prop :=
  j.out = some tgt.outLvl ∧ tgt.baseD = j.baseD ∧ tgt.reqFacts = j.reqFacts

private def CrossLabelValidMatch {rs ts : List Ty}
    (jl : CrossLabelFlat UnitV rs ts) (j : CrossLabel UnitV (fun _ => Unit) rs ts) : Prop :=
  CrossTargetValidMatch jl.target j.target ∧
    ∀ facts₀ ovd args₀, inlineHeadOkFlat jl facts₀ ovd args₀ = (j.inline? facts₀ ovd args₀).isSome

private def CrossLabelRealMatch {rs ts : List Ty}
    (jl : CrossLabelFlat K rs ts) (j : CrossLabel K KL rs ts) : Prop :=
  CrossTargetRealMatch jl.target j.target ∧
    ∀ facts₀ ovd old args₀,
      ORel (fun tf e => tf = toTFlat e ovd old)
        (inlineHeadEmitFlat jl facts₀ ovd old args₀) (j.inline? facts₀ ovd args₀)

private theorem noneOptPVals_eq_mkFreshTup {W : Ty → Type} :
    (ts : List Ty) → (inD outD : Nat) →
    mkFreshTup (fun t _ od => PVal.fresh (V := CTOptV W) t none od) ts inD outD =
      freshPVals ts (noneOptTup ts) outD
  | [], _, _ => rfl
  | _ :: ts, inD, outD => congrArg (_, ·) (noneOptPVals_eq_mkFreshTup ts (inD + 1) (outD + 1))

private theorem freshOptPVals_levels_eq_mkFreshTup :
    (ts : List Ty) → (inD outD : Nat) →
    mkFreshTup (fun t _ od => PVal.fresh (V := CTOptV K) t (some od) od) ts inD outD =
      freshOptPVals ts (Tup.levels ts outD) outD
  | [], _, _ => rfl
  | _ :: ts, inD, outD =>
    congrArg (_, ·) (freshOptPVals_levels_eq_mkFreshTup ts (inD + 1) (outD + 1))

private theorem tupFreshUnitOpt_pval_eq :
    (ts : List Ty) → (xs : Tup K ts) → (n : Nat) →
    tupFreshWith (fun {t} _ next => PVal.fresh (V := CTOptV UnitV) t (some ()) next) ts xs n =
      freshOptPVals ts (Tup.units ts) n
  | [], (), _ => rfl
  | _ :: ts, (_, xs), n => congrArg (_, ·) (tupFreshUnitOpt_pval_eq ts xs (n + 1))

private theorem tupFreshSomeOpt_pval_eq :
    (ts : List Ty) → (xs : Tup K ts) → (n : Nat) →
    tupFreshWith (fun {t} x next => PVal.fresh (V := CTOptV K) t (some x) next) ts xs n =
      freshOptPVals ts xs n
  | [], (), _ => rfl
  | _ :: ts, (_, xs), n => congrArg (_, ·) (tupFreshSomeOpt_pval_eq ts xs (n + 1))

private theorem plainTargetsFlat_valid_match {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (next outLD : Nat) → (sig : List (List Ty)) →
    TRel (fun _ tgt (j : CrossLabel V L rs _) => CrossTargetValidMatch tgt j.target)
      (plainTargetsFlat next outLD sig) (plainCrossLabelsNone (V := V) (L := L) (rs := rs) next sig)
  | _, _, [] => .nil
  | next, outLD, _ :: sig =>
    .cons ⟨rfl, rfl⟩ (plainTargetsFlat_valid_match next (outLD + 1) sig)

private theorem plainTargetsFlat_real_match {rs : List Ty} :
    (next outLD : Nat) → (sig : List (List Ty)) →
    TRel (fun _ tgt (j : CrossLabel K KL rs _) => CrossTargetRealMatch tgt j.target)
      (plainTargetsFlat next outLD sig)
      (plainCrossLabelsSome (V := K) (rs := rs) next (Tup.levels sig outLD))
  | _, _, [] => .nil
  | next, outLD, _ :: sig =>
    .cons ⟨rfl, rfl, rfl⟩ (plainTargetsFlat_real_match next (outLD + 1) sig)

private theorem buildCrossTargetsFlat_valid_match {V : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} (next : Nat) : (bfs : List (List BoolFact)) → (sig : List (List Ty)) →
    (outLD : Nat) →
    TRel (fun _ jl (j : CrossLabel V L rs _) => CrossTargetValidMatch jl.target j.target)
      (buildCrossTargetsFlat (V := V) (rs := rs) next bfs sig outLD)
      (buildCrossValidTargets (V := V) (L := L) (rs := rs) next bfs sig)
  | _, [], _ => .nil
  | bfs, _ :: sig, outLD =>
    .cons ⟨rfl, rfl⟩ (buildCrossTargetsFlat_valid_match next bfs.tail sig (outLD + 1))

private theorem buildCrossTargetsFlat_valid_lbl_match {rs : List Ty}
    (next : Nat) : (bfs : List (List BoolFact)) → (sig : List (List Ty)) → (outLD : Nat) →
    TRel (fun _ => CrossLabelValidMatch (rs := rs))
      (buildCrossTargetsFlat (V := UnitV) (rs := rs) next bfs sig outLD)
      (buildCrossValidTargets (V := UnitV) (L := fun _ => Unit) (rs := rs) next bfs sig)
  | _, [], _ => .nil
  | bfs, _ :: sig, outLD =>
    .cons ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
      (buildCrossTargetsFlat_valid_lbl_match next bfs.tail sig (outLD + 1))

private theorem buildCrossTargetsFlat_real_match {rs : List Ty} (next : Nat) :
    (bfs : List (List BoolFact)) → (sig : List (List Ty)) → (outLD : Nat) →
    TRel (fun _ => CrossLabelRealMatch (rs := rs))
      (buildCrossTargetsFlat (V := K) (rs := rs) next bfs sig outLD)
      (buildCrossTargets (V := K) (rs := rs) next bfs (Tup.levels sig outLD))
  | _, [], _ => .nil
  | bfs, _ :: sig, outLD =>
    .cons ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => trivial⟩
      (buildCrossTargetsFlat_real_match next bfs.tail sig (outLD + 1))

private theorem stripCrossTargets_match {V W : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {R : ∀ {ts}, CrossTargetFlat ts → CrossTarget L ts → Prop} :
    {sig : List (List Ty)} → {lsF : Tup (CrossLabelFlat V rs) sig} →
    {lsP : Tup (CrossLabel W L rs) sig} →
    TRel (fun _ jl j => R jl.target j.target) lsF lsP →
    TRel (fun _ tgt j => R tgt j.target) (stripCrossTargets lsF) lsP
  | [], (), (), .nil => .nil
  | _ :: _, (_, _), (_, _), .cons h hs => .cons h (stripCrossTargets_match hs)

private theorem toTBlocks_mkCrossHltBlocks {rs : List Ty} :
    (sig : List (List Ty)) → (vd ld : Nat) →
    toTBlocks (mkCrossHltBlocks (V := K) (L := KL) (rs := rs) sig) vd ld =
      mkCrossHltBlocksFlat sig
  | [], _, _ => rfl
  | _ :: sig, vd, ld => congrArg (TBlocks.cons .hlt) (toTBlocks_mkCrossHltBlocks sig vd ld)

/-! ## 3. `validateCrossTailFlat`, `validateCrossInlineHeadFlat`, and `rewriteCross*Flat` -/

private theorem validateCrossTailFlat_both {W : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inD outD inLD} {_outLD : Nat} {inE inLE}
      (facts : List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ tgt (j : CrossLabel W L rs _) =>
        CrossTargetValidMatch tgt j.target) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      validateCrossTailFlat inD inE inLD inLE outD facts tf =
        validateCrossTail outD facts (denote (PVal (CTOptV W)) (CrossLabel W L rs) tf vs ls)) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inLD} {_outLD : Nat} {inE inLE} (facts : List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ tgt (j : CrossLabel W L rs _) =>
        CrossTargetValidMatch tgt j.target) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      validateCrossTailFlatB inD inE inLD inLE outD facts tb =
        validateCrossTailB outD facts
          (denoteB (PVal (CTOptV W)) (CrossLabel W L rs) tb vs ls)) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ tgt (j : CrossLabel W L rs _) =>
        CrossTargetValidMatch tgt j.target) inLD inLE ls) ⟨
    @fun ts _ _ _ _ inD outD _ _ inE _ facts op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha)]
      dsimp only [validateCrossTailFlat]
      cases hst : pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
      | elim res =>
        rw [validateCrossTail_let_elim hst]
        exact ih (outVD' := outD) (outLD' := 0) facts
          (ctxTypes_pushTup_rev res hΓ) (trieCtxMatch_insertTupEnv hmV res) hlr hk
      | emit _ wrap =>
        rw [validateCrossTail_let_emit hst]
        exact ih (outVD' := outD + ts.length) (outLD' := 0) facts
          (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk,
    fun facts _ k hΓ _ hmV hlr hwf ih =>
      ih (outVD' := _ + 1) (outLD' := 0) facts (.cons hΓ) (hmV.cons i64 _) hlr (wf_roAddr hwf),
    fun facts _ k hΓ _ hmV hlr hwf ih =>
      ih (outVD' := _ + 1) (outLD' := 0) facts (.cons hΓ) (hmV.cons i64 _) hlr (wf_fnAddr hwf),
    fun facts t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      rw [denote_load_some (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      exact ih (outVD' := _ + 1) (outLD' := 0) facts (.cons hΓ) (hmV.cons t _) hlr hk,
    fun facts v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      rw [denote_store_some (denoteArg_eq_some_resolveEnvArg hΓ hmV v hv)
        (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      exact ih (outLD' := 0) facts hΓ hmV hlr hk,
    @fun _ _ _ _ _ _ _ _ _ _ _ hint facts _ bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      rw [denote_call_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      exact ih (outVD' := _ + bs.length) (outLD' := 0) facts
        (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk,
    fun facts _ bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      rw [denote_callTable_some (denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      exact ih (outVD' := _ + bs.length) (outLD' := 0) facts
        (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk,
    fun facts fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      rw [denote_callInd_some (denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      exact ih (outVD' := _ + bs.length) (outLD' := 0) facts
        (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [validateCrossTailFlat.eq_def, denote.eq_def, validateCrossTail.eq_def],
    fun facts c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hmV c hc)]
      exact resolveBool_match_congr (resolveBool? facts (resolveEnvArg _ _ c))
        (iht facts ht) (ihe facts he) (congrArg₂ (· && ·) (iht _ ht) (ihe _ he)),
    fun _ j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w₁, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_some hlk (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      dsimp only [validateCrossTailFlat]
      delta validateCrossTail; dsimp only [Expr.brecOn, validateCrossTail._f]
      rw [hres]; dsimp only; rw [hm.1, hm.2],
    fun _ vs' hΓ _ hmV _ hwf => by
      rw [denote_ret_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf)]; rfl,
    fun _ _ args hΓ _ hmV _ hwf => by
      rw [denote_exit_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf)]; rfl,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    @fun ts _ _ _ _ _ inD outD _ _ inE _ facts b bs hΓ _ hmV hlr hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      have hfresh := trieCtxMatch_insertFreshWith
        (fun t _ od => PVal.fresh (V := CTOptV W) t none od) hmV ts outD
      rw [← insertTupEnv_mkFreshTup_eq_insertFreshWith, noneOptPVals_eq_mkFreshTup] at hfresh
      exact congrArg₂ (· && ·)
        (ih (outVD' := outD + ts.length) (outLD' := 0) facts
          (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hb)
        (ihs facts hbs)⟩

private theorem validateCrossInlineHeadFlat_eq {W : Ty → Type} {L : List Ty → Type}
    {rs : List Ty} : (fuel : Nat) → (tf : TFlat rs) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × PVal (CTOptV W) t)} →
    {ls : List ((ts : List Ty) × CrossLabel W L rs ts)} →
    {inD inLD outD : Nat} →
    {inE : Trie ((t : Ty) × PVal (CTOptV W) t)} →
    {inLE : Trie ((ts : List Ty) × CrossTargetFlat ts)} →
    (facts : List BoolFact) → CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
    TrieRelMatch (fun _ tgt (j : CrossLabel W L rs _) => CrossTargetValidMatch tgt j.target)
      inLD inLE ls →
    tf.wfCheck Γ Δ = true →
    validateCrossInlineHeadFlat fuel inD inE inLD inLE outD facts tf =
      validateCrossInlineHead fuel outD facts
        (denote (PVal (CTOptV W)) (CrossLabel W L rs) tf vs ls)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, Δ, vs, ls, inD, inLD, outD, inE, inLE, facts, hΓ, hΔ, hmV, hmL, hwf => by
    cases tf with
    | @let_ ts op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf
      rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha)]
      dsimp only [validateCrossInlineHeadFlat, validateCrossInlineHead]
      cases pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
      | elim res =>
        exact validateCrossInlineHeadFlat_eq fuel k
          facts (ctxTypes_pushTup_rev res hΓ) hΔ (trieCtxMatch_insertTupEnv hmV res) hmL hk
      | emit _ wrap =>
        exact validateCrossInlineHeadFlat_eq fuel k
          facts (ctxTypes_pushTup_rev _ hΓ) hΔ (trieCtxMatch_insertTupEnv hmV _) hmL hk
    | @group innerSig bs k =>
      obtain ⟨hb, hk⟩ := wf_group hwf
      have hplain := plainTargetsFlat_valid_match (V := W) (L := L) (rs := rs) outD 0 innerSig
      have hmL' := TrieRelMatch.pushTup hplain hmL
      have hΔ' := ctxTypes_pushTup_rev (plainCrossLabelsNone (V := W) (L := L) (rs := rs)
        outD innerSig) hΔ
      exact congrArg₂ (· && ·)
        (validateCrossTailFlat_both.2 bs (_outLD := 0) facts hΓ hΔ' hmV ⟨hΔ', hmL'⟩ hb)
        (validateCrossInlineHeadFlat_eq fuel k facts hΓ hΔ' hmV hmL' hk)
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hmV c hc)]
      exact resolveBool_match_congr (resolveBool? facts (resolveEnvArg inD inE c))
        (validateCrossTailFlat_both.1 t (_outLD := 0) facts hΓ hΔ hmV ⟨hΔ, hmL⟩ ht)
        (validateCrossTailFlat_both.1 e (_outLD := 0) facts hΓ hΔ hmV ⟨hΔ, hmL⟩ he)
        rfl
    | roAddr _ _ => rfl
    | fnAddr _ _ => rfl
    | load _ a _ =>
      rw [denote_load_some (denoteArg_eq_some_resolveEnvArg hΓ hmV a (wf_load hwf).1)]; rfl
    | store v a _ =>
      obtain ⟨hv, ha, _⟩ := wf_store hwf
      rw [denote_store_some (denoteArg_eq_some_resolveEnvArg hΓ hmV v hv)
        (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]; rfl
    | call _ _ args _ =>
      rw [denote_call_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args (wf_call hwf).1)]; rfl
    | callTable _ _ idx args _ =>
      obtain ⟨hi, ha, _⟩ := wf_callTable hwf
      rw [denote_callTable_some (denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]; rfl
    | callInd fn _ args _ =>
      obtain ⟨hf, ha, _⟩ := wf_callInd hwf
      rw [denote_callInd_some (denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]; rfl
    | stackalloc _ _ _ _ _ => rfl
    | jump j args =>
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, _, _, hlk, _⟩ := TrieRelMatch.resolveLabel_rel hΔ hmL hj
      rw [denote_jump_some hlk (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]; rfl
    | ret vs' =>
      rw [denote_ret_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf)]; rfl
    | exit _ args =>
      rw [denote_exit_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf)]; rfl
    | hlt => rfl

private theorem rewriteCrossTailFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inD outD inLD outLD inE inLE} (facts : List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) =>
        CrossTargetRealMatch tgt j.target) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      toTFlat (rewriteCrossTail outD facts (denote (PVal (CTOptV K)) (CrossLabel K KL rs) tf vs ls))
          outD outLD =
        rewriteCrossTailFlat inD inE inLD inLE outD outLD facts tf) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inLD outLD inE inLE} (facts : List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) =>
        CrossTargetRealMatch tgt j.target) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      toTBlocks (rewriteCrossTailB outD facts
          (denoteB (PVal (CTOptV K)) (CrossLabel K KL rs) tb vs ls)) outD outLD =
        rewriteCrossTailFlatB inD inE inLD inLE outD outLD facts tb) := by
  refine relSim_mutual
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) =>
        CrossTargetRealMatch tgt j.target) inLD inLE ls) ⟨
    @fun ts _ _ _ _ inD outD _ outLD inE _ facts op k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha)]
      dsimp only [rewriteCrossTailFlat]
      cases hst : pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
      | elim res =>
        rw [rewriteCrossTail_let_elim hst]
        exact ih (outVD' := outD) (outLD' := outLD) facts
          (ctxTypes_pushTup_rev res hΓ) (trieCtxMatch_insertTupEnv hmV res) hlr hk
      | emit op' wrap =>
        dsimp only
        cases hr : toRealOp? op' with
        | none => rw [rewriteCrossTail_let_emit_none hst hr]; rfl
        | some rop' =>
          rw [rewriteCrossTail_let_emit_some hst hr]
          exact congrArg (TFlat.let_ ⟨rop'.code, idxArgs outD rop'.args⟩)
            (ih (outVD' := outD + ts.length) (outLD' := outLD) facts
              (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk),
    fun facts sym k hΓ _ hmV hlr hwf ih =>
      congrArg (TFlat.roAddr sym)
        (ih (outVD' := _ + 1) facts (.cons hΓ) (hmV.cons i64 _) hlr (wf_roAddr hwf)),
    fun facts sym k hΓ _ hmV hlr hwf ih =>
      congrArg (TFlat.fnAddr sym)
        (ih (outVD' := _ + 1) facts (.cons hΓ) (hmV.cons i64 _) hlr (wf_fnAddr hwf)),
    fun facts t a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      rw [denote_load_some (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      dsimp only [rewriteCrossTailFlat]
      cases hr : toRealArg? (pOut (resolveEnvArg _ _ a)) with
      | none => rw [rewriteCrossTail_load_none hr]; rfl
      | some ra =>
        rw [rewriteCrossTail_load_some hr]
        exact congrArg (TFlat.load t (idxArg _ ra))
          (ih (outVD' := _ + 1) facts (.cons hΓ) (hmV.cons t _) hlr hk),
    fun facts v a k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      rw [denote_store_some (denoteArg_eq_some_resolveEnvArg hΓ hmV v hv)
        (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      dsimp only [rewriteCrossTailFlat]
      cases hrv : toRealArg? (pOut (resolveEnvArg _ _ v)) with
      | none => rw [rewriteCrossTail_store_noneL hrv]; rfl
      | some _ =>
        cases hra : toRealArg? (pOut (resolveEnvArg _ _ a)) with
        | none => rw [rewriteCrossTail_store_noneR hra]; rfl
        | some _ =>
          rw [rewriteCrossTail_store_some hrv hra]
          exact congrArg (TFlat.store _ _) (ih facts hΓ hmV hlr hk),
    @fun _ _ _ _ _ _ _ _ _ _ _ hint facts _ bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      rw [denote_call_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      dsimp only [rewriteCrossTailFlat]
      cases hr : toRealArgs? (tupPOut (resolveEnvArgs _ _ args)) with
      | none => rw [rewriteCrossTail_call_none hr]; rfl
      | some _ =>
        rw [rewriteCrossTail_call_some hr]
        exact congrArg (TFlat.call _ bs _ · hint)
          (ih (outVD' := _ + bs.length) facts (ctxTypes_pushTup_rev _ hΓ)
            (trieCtxMatch_insertTupEnv hmV _) hlr hk),
    fun facts _ bs idx args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      rw [denote_callTable_some (denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      dsimp only [rewriteCrossTailFlat]
      cases hri : toRealArg? (pOut (resolveEnvArg _ _ idx)) with
      | none => rw [rewriteCrossTail_callTable_noneL hri]; rfl
      | some _ =>
        cases hra : toRealArgs? (tupPOut (resolveEnvArgs _ _ args)) with
        | none => rw [rewriteCrossTail_callTable_noneR hra]; rfl
        | some _ =>
          rw [rewriteCrossTail_callTable_some hri hra]
          exact congrArg (TFlat.callTable _ bs _ _)
            (ih (outVD' := _ + bs.length) facts (ctxTypes_pushTup_rev _ hΓ)
              (trieCtxMatch_insertTupEnv hmV _) hlr hk),
    fun facts fn bs args k hΓ _ hmV hlr hwf ih => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      rw [denote_callInd_some (denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      dsimp only [rewriteCrossTailFlat]
      cases hrf : toRealArg? (pOut (resolveEnvArg _ _ fn)) with
      | none => rw [rewriteCrossTail_callInd_noneL hrf]; rfl
      | some _ =>
        cases hra : toRealArgs? (tupPOut (resolveEnvArgs _ _ args)) with
        | none => rw [rewriteCrossTail_callInd_noneR hra]; rfl
        | some _ =>
          rw [rewriteCrossTail_callInd_some hrf hra]
          exact congrArg (TFlat.callInd _ bs _)
            (ih (outVD' := _ + bs.length) facts (ctxTypes_pushTup_rev _ hΓ)
              (trieCtxMatch_insertTupEnv hmV _) hlr hk),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [rewriteCrossTail.eq_def, denote.eq_def, rewriteCrossTailFlat.eq_def]; rfl,
    fun facts c t e hΓ _ hmV _ hwf iht ihe => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hmV c hc)]
      dsimp only [rewriteCrossTailFlat]
      cases hrb : resolveBool? facts (resolveEnvArg _ _ c) with
      | some b =>
        rw [rewriteCrossTail_jnz_some hrb]
        cases b with | true => exact iht facts ht | false => exact ihe facts he
      | none =>
        cases hr : toRealArg? (pOut (resolveEnvArg _ _ c)) with
        | none => rw [rewriteCrossTail_jnz_none_none hrb hr]; rfl
        | some _ =>
          rw [rewriteCrossTail_jnz_none_some hrb hr]
          exact congrArg₂ (TFlat.jnz _) (iht _ ht) (ihe _ he),
    fun facts j args hΓ _ hmV hlr hwf => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w₁, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_some hlk (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      delta rewriteCrossTail
      dsimp only [Expr.brecOn, rewriteCrossTail._f, rewriteCrossTailFlat]
      rw [hres, hm.1]
      cases tupPOutReal? (resolveBoolArgs facts (resolveEnvArgs _ _ args)) <;> rfl,
    fun facts vs' hΓ _ hmV _ hwf => by
      rw [denote_ret_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf)]
      delta rewriteCrossTail
      dsimp only [Expr.brecOn, rewriteCrossTail._f, rewriteCrossTailFlat]
      cases tupPOutReal? (resolveBoolArgs facts (resolveEnvArgs _ _ vs')) <;> rfl,
    fun facts _ args hΓ _ hmV _ hwf => by
      rw [denote_exit_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf)]
      delta rewriteCrossTail
      dsimp only [Expr.brecOn, rewriteCrossTail._f, rewriteCrossTailFlat]
      cases tupPOutReal? (resolveBoolArgs facts (resolveEnvArgs _ _ args)) <;> rfl,
    fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,
    @fun ts _ _ _ _ _ inD outD _ outLD inE _ facts b bs hΓ _ hmV hlr hwf ih ihs => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      have hfresh := trieCtxMatch_insertFreshWith
        (fun t _ od => PVal.fresh (V := CTOptV K) t (some od) od) hmV ts outD
      rw [← insertTupEnv_mkFreshTup_eq_insertFreshWith,
        freshOptPVals_levels_eq_mkFreshTup] at hfresh
      exact congrArg₂ TBlocks.cons
        (ih (outVD' := outD + ts.length) (outLD' := outLD) facts
          (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hb)
        (ihs facts hbs)⟩

private theorem rewriteCrossInlineHeadFlat_eq {rs : List Ty} : (fuel : Nat) → (tf : TFlat rs) →
    {Γ : List Ty} → {Δ : List (List Ty)} →
    {vs : List ((t : Ty) × PVal (CTOptV K) t)} →
    {ls : List ((ts : List Ty) × CrossLabel K KL rs ts)} →
    {inD inLD outD outLD : Nat} →
    {inE : Trie ((t : Ty) × PVal (CTOptV K) t)} →
    {inLE : Trie ((ts : List Ty) × CrossTargetFlat ts)} →
    (facts : List BoolFact) → CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
    TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) => CrossTargetRealMatch tgt j.target)
      inLD inLE ls →
    tf.wfCheck Γ Δ = true →
    toTFlat (rewriteCrossInlineHead fuel outD facts
        (denote (PVal (CTOptV K)) (CrossLabel K KL rs) tf vs ls)) outD outLD =
      rewriteCrossInlineHeadFlat fuel inD inE inLD inLE outD outLD facts tf
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, tf, Γ, Δ, vs, ls, inD, inLD, outD, outLD, inE, inLE, facts,
      hΓ, hΔ, hmV, hmL, hwf => by
    cases tf with
    | @let_ ts op k =>
      obtain ⟨ha, hk⟩ := wf_let hwf
      rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha)]
      dsimp only [rewriteCrossInlineHead, rewriteCrossInlineHeadFlat]
      cases pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
      | elim res =>
        exact rewriteCrossInlineHeadFlat_eq fuel k
          facts (ctxTypes_pushTup_rev res hΓ) hΔ (trieCtxMatch_insertTupEnv hmV res) hmL hk
      | emit op' wrap =>
        dsimp only
        cases toRealOp? op' with
        | none => rfl
        | some rop' =>
          exact congrArg (TFlat.let_ ⟨rop'.code, idxArgs outD rop'.args⟩)
            (rewriteCrossInlineHeadFlat_eq fuel k
              facts (ctxTypes_pushTup_rev _ hΓ) hΔ (trieCtxMatch_insertTupEnv hmV _) hmL hk)
    | @group innerSig bs k =>
      obtain ⟨hb, hk⟩ := wf_group hwf
      have hplain := plainTargetsFlat_real_match (rs := rs) outD outLD innerSig
      have hmL' := TrieRelMatch.pushTup hplain hmL
      have hΔ' := ctxTypes_pushTup_rev (plainCrossLabelsSome (V := K) (rs := rs)
        outD (Tup.levels innerSig outLD)) hΔ
      exact congrArg₂ TFlat.group
        (rewriteCrossTailFlat_both.2 bs facts hΓ hΔ' hmV ⟨hΔ', hmL'⟩ hb)
        (rewriteCrossInlineHeadFlat_eq fuel k facts hΓ hΔ' hmV hmL' hk)
    | jnz c t e =>
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hmV c hc)]
      dsimp only [rewriteCrossInlineHead, rewriteCrossInlineHeadFlat]
      cases resolveBool? facts (resolveEnvArg inD inE c) with
      | none => rfl
      | some b =>
        cases b with
        | true => exact rewriteCrossTailFlat_both.1 t facts hΓ hΔ hmV ⟨hΔ, hmL⟩ ht
        | false => exact rewriteCrossTailFlat_both.1 e facts hΓ hΔ hmV ⟨hΔ, hmL⟩ he
    | roAddr _ _ => rfl
    | fnAddr _ _ => rfl
    | load _ a _ =>
      rw [denote_load_some (denoteArg_eq_some_resolveEnvArg hΓ hmV a (wf_load hwf).1)]; rfl
    | store v a _ =>
      obtain ⟨hv, ha, _⟩ := wf_store hwf
      rw [denote_store_some (denoteArg_eq_some_resolveEnvArg hΓ hmV v hv)
        (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]; rfl
    | call _ _ args _ =>
      rw [denote_call_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args (wf_call hwf).1)]; rfl
    | callTable _ _ idx args _ =>
      obtain ⟨hi, ha, _⟩ := wf_callTable hwf
      rw [denote_callTable_some (denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]; rfl
    | callInd fn _ args _ =>
      obtain ⟨hf, ha, _⟩ := wf_callInd hwf
      rw [denote_callInd_some (denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]; rfl
    | stackalloc _ _ _ _ _ => rfl
    | jump j args =>
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨_, _, _, hlk, _⟩ := TrieRelMatch.resolveLabel_rel hΔ hmL hj
      rw [denote_jump_some hlk (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]; rfl
    | ret vs' =>
      rw [denote_ret_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf)]; rfl
    | exit _ args =>
      rw [denote_exit_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf)]; rfl
    | hlt => rfl

/-! ## 4. `validateCrossPlanFlat`, `rewriteCrossPlanFlat`, and `pathCondOptFlat_eq` -/

private theorem attachCrossInlinesFlat_valid_match {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × PVal (CTOptV UnitV) t)}
    {ls : List ((ts : List Ty) × CrossLabel UnitV (fun _ => Unit) rs ts)}
    {inD inLD : Nat}
    {inE : Trie ((t : Ty) × PVal (CTOptV UnitV) t)}
    {inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inD inE vs)
    (hmL : TrieRelMatch (fun _ tgt (j : CrossLabel UnitV (fun _ => Unit) rs _) =>
      CrossTargetValidMatch tgt j.target) inLD inLE_tgt ls) :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs : TBlocks rs sig) → bs.wfCheck Γ Δ = true →
    {lsF : Tup (CrossLabelFlat UnitV rs) sig} →
    {lsP : Tup (CrossLabel UnitV (fun _ => Unit) rs) sig} →
    TRel (fun _ => CrossLabelValidMatch (rs := rs)) lsF lsP →
    TRel (fun _ => CrossLabelValidMatch (rs := rs))
      (attachCrossInlinesFlat inD inE inLD inLE_tgt blkInl bs lsF)
      (attachCrossInlines blkInl (denoteB (PVal (CTOptV UnitV))
        (CrossLabel UnitV (fun _ => Unit) rs) bs vs ls) lsP)
  | _, [], .nil, _, (), (), .nil => .nil
  | [], _ :: _, .cons _ bs, hwf, (_, _), (_, _), .cons hl hls =>
    .cons hl (attachCrossInlinesFlat_valid_match hΓ hΔ hmV hmL [] bs (wf_cons hwf).2 hls)
  | inl :: inls, _ :: _, .cons b bs, hwf, (lF, _), (lP, _), .cons hl hls => by
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    refine .cons ?_ (attachCrossInlinesFlat_valid_match hΓ hΔ hmV hmL inls bs hbs hls)
    cases inl with
    | false => exact hl
    | true =>
      refine ⟨hl.1, fun facts₀ ovd args₀ => ?_⟩
      have hmV' := trieCtxMatch_insertTupEnv hmV args₀
      change validateCrossInlineHeadFlat 16 _ _ _ _ _ _ _ =
        (if validateCrossInlineHead 16 _ _ _ then some _ else none).isSome
      rw [validateCrossInlineHeadFlat_eq 16 b (facts₀.filter (boolFactScoped ovd))
        (ctxTypes_pushTup_rev args₀ hΓ) hΔ hmV' hmL hb]
      cases validateCrossInlineHead 16 ovd (facts₀.filter (boolFactScoped ovd))
          (denote _ _ b (pushTup args₀ vs) ls) <;> rfl

private theorem attachCrossInlinesFlat_real_match {rs : List Ty}
    {Γ : List Ty} {Δ : List (List Ty)}
    {vs : List ((t : Ty) × PVal (CTOptV K) t)}
    {ls : List ((ts : List Ty) × CrossLabel K KL rs ts)}
    {inD inLD : Nat}
    {inE : Trie ((t : Ty) × PVal (CTOptV K) t)}
    {inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts)}
    (hΓ : CtxTypes Γ vs) (hΔ : CtxTypes Δ ls) (hmV : TrieCtxMatch inD inE vs)
    (hmL : TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) =>
      CrossTargetRealMatch tgt j.target) inLD inLE_tgt ls) :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    (bs : TBlocks rs sig) → bs.wfCheck Γ Δ = true →
    {lsF : Tup (CrossLabelFlat K rs) sig} → {lsP : Tup (CrossLabel K KL rs) sig} →
    TRel (fun _ => CrossLabelRealMatch (rs := rs)) lsF lsP →
    TRel (fun _ => CrossLabelRealMatch (rs := rs))
      (attachCrossInlinesFlat inD inE inLD inLE_tgt blkInl bs lsF)
      (attachCrossInlines blkInl (denoteB (PVal (CTOptV K)) (CrossLabel K KL rs) bs vs ls) lsP)
  | _, [], .nil, _, (), (), .nil => .nil
  | [], _ :: _, .cons _ bs, hwf, (_, _), (_, _), .cons hl hls =>
    .cons hl (attachCrossInlinesFlat_real_match hΓ hΔ hmV hmL [] bs (wf_cons hwf).2 hls)
  | inl :: inls, _ :: _, .cons b bs, hwf, (lF, _), (lP, _), .cons hl hls => by
    obtain ⟨hb, hbs⟩ := wf_cons hwf
    refine .cons ?_ (attachCrossInlinesFlat_real_match hΓ hΔ hmV hmL inls bs hbs hls)
    cases inl with
    | false => exact hl
    | true =>
      refine ⟨hl.1, fun facts₀ ovd old args₀ => ?_⟩
      have hmV' := trieCtxMatch_insertTupEnv hmV args₀
      have hval := validateCrossInlineHeadFlat_eq 16 b
        (facts₀.filter (boolFactScoped ovd)) (ctxTypes_pushTup_rev args₀ hΓ) hΔ hmV'
        (TrieRelMatch.mono (fun h => h.2) hmL) hb (outD := ovd)
      change ORel _
        (if validateCrossInlineHeadFlat 16 _ _ _ _ _ _ _ then some _ else none)
        (if validateCrossInlineHead 16 _ _ _ then some _ else none)
      rw [hval]
      cases validateCrossInlineHead 16 ovd (facts₀.filter (boolFactScoped ovd))
          (denote _ _ b (pushTup args₀ vs) ls) with
      | false => trivial
      | true =>
        exact (rewriteCrossInlineHeadFlat_eq 16 b (facts₀.filter (boolFactScoped ovd))
          (ctxTypes_pushTup_rev args₀ hΓ) hΔ hmV' hmL hb).symm

private theorem attachCrossInlines_tgt_right {rs : List Ty} {V : Ty → Type} {L : List Ty → Type}
    {R : ∀ {ts}, CrossTargetFlat ts → CrossTarget L ts → Prop} :
    (blkInl : List Bool) → {sig : List (List Ty)} →
    (bsP : Blocks (PVal (CTOptV V)) (CrossLabel V L rs) rs sig) →
    {lsF : Tup (CrossLabelFlat V rs) sig} → {lsP : Tup (CrossLabel V L rs) sig} →
    TRel (fun _ jl j => R jl.target j.target) lsF lsP →
    TRel (fun _ jl j => R jl.target j.target) lsF (attachCrossInlines blkInl bsP lsP)
  | _, [], .nil, (), (), .nil => .nil
  | [], _ :: _, .cons _ bsP, (_, _), (_, _), .cons hl hls =>
    .cons hl (attachCrossInlines_tgt_right [] bsP hls)
  | inl :: inls, _ :: _, .cons _ bsP, (_, _), (_, _), .cons hl hls => by
    refine .cons ?_ (attachCrossInlines_tgt_right inls bsP hls)
    cases inl <;> exact hl

private theorem validateCrossPlanFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inD outD inLD} {_outLD : Nat} {inE inLE}
      (s : CrossPlan × List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CrossLabelValidMatch (rs := rs)) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      ∀ (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts)),
        TrieRelMatch (fun _ tgt (j : CrossLabel UnitV (fun _ => Unit) rs _) =>
          CrossTargetValidMatch tgt j.target) inLD inLE_tgt ls →
      validateCrossPlanFlat inD inE inLD inLE inLE_tgt outD s.2 s.1 tf =
        validateCrossPlan outD s.2 s.1
          (denote (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) tf vs ls)) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inLD} {_outLD : Nat} {inE inLE}
      (sb : CrossPlanB × List (List BoolFact)),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CrossLabelValidMatch (rs := rs)) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      ∀ (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts)),
        TrieRelMatch (fun _ tgt (j : CrossLabel UnitV (fun _ => Unit) rs _) =>
          CrossTargetValidMatch tgt j.target) inLD inLE_tgt ls →
      validateCrossPlanFlatB inD inE inLD inLE inLE_tgt outD sb.2 sb.1 tb =
        validateCrossPlanB outD sb.2 sb.1
          (denoteB (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) tb vs ls)) := by
  refine relSim_mutual
    (S := CrossPlan × List BoolFact) (SB := CrossPlanB × List (List BoolFact))
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CrossLabelValidMatch (rs := rs)) inLD inLE ls) ⟨
    @fun ts _ _ _ _ inD outD _ _ inE _ ⟨plan, facts⟩ op k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha)]
      cases plan with
      | node1 pk =>
        dsimp only [validateCrossPlanFlat, validateCrossPlan]
        cases pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
        | elim res =>
          exact ih (outVD' := outD) (outLD' := 0) (pk, facts)
            (ctxTypes_pushTup_rev res hΓ) (trieCtxMatch_insertTupEnv hmV res) hlr hk inLE_tgt htgt
        | emit _ wrap =>
          exact ih (outVD' := outD + ts.length) (outLD' := 0) (pk, facts)
            (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt
      | _ => rfl,
    fun ⟨plan, facts⟩ _ k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      cases plan with
      | node1 pk =>
        exact ih (outVD' := _ + 1) (outLD' := 0) (pk, facts)
          (.cons hΓ) (hmV.cons i64 _) hlr (wf_roAddr hwf) inLE_tgt htgt
      | _ => rfl,
    fun ⟨plan, facts⟩ _ k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      cases plan with
      | node1 pk =>
        exact ih (outVD' := _ + 1) (outLD' := 0) (pk, facts)
          (.cons hΓ) (hmV.cons i64 _) hlr (wf_fnAddr hwf) inLE_tgt htgt
      | _ => rfl,
    fun ⟨plan, facts⟩ t a k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      rw [denote_load_some (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := _ + 1) (outLD' := 0) (pk, facts)
          (.cons hΓ) (hmV.cons t _) hlr hk inLE_tgt htgt
      | _ => rfl,
    fun ⟨plan, facts⟩ v a k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      rw [denote_store_some (denoteArg_eq_some_resolveEnvArg hΓ hmV v hv)
        (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      cases plan with
      | node1 pk => exact ih (outLD' := 0) (pk, facts) hΓ hmV hlr hk inLE_tgt htgt
      | _ => rfl,
    @fun _ _ _ _ _ _ _ _ _ _ _ hint ⟨plan, facts⟩ _ bs args k hΓ _ hmV hlr hwf ih inLE_tgt
        htgt => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      rw [denote_call_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := _ + bs.length) (outLD' := 0) (pk, facts)
          (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt
      | _ => rfl,
    fun ⟨plan, facts⟩ _ bs idx args k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      rw [denote_callTable_some (denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := _ + bs.length) (outLD' := 0) (pk, facts)
          (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt
      | _ => rfl,
    fun ⟨plan, facts⟩ fn bs args k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      rw [denote_callInd_some (denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | node1 pk =>
        exact ih (outVD' := _ + bs.length) (outLD' := 0) (pk, facts)
          (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt
      | _ => rfl,
    @fun _ _ _ _ _ outD _ _ _ _ ⟨plan, facts⟩ _ _ ts body k hΓ _ hmV hlr hwf ihb ihk
        inLE_tgt htgt => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote]
      cases plan with
      | node2 pb pk =>
        dsimp only [validateCrossPlanFlat, validateCrossPlan]
        have hmLb : TrieRelMatch (f₁ := CrossLabelFlat UnitV rs)
            (f₂ := CrossLabel UnitV (fun _ => Unit) rs)
            (fun ts => CrossLabelValidMatch (rs := rs) (ts := ts)) 1
            (Trie.empty.insert 0 ⟨ts, (⟨⟨0, outD, []⟩, none⟩ : CrossLabelFlat UnitV rs ts)⟩)
            ([⟨ts, (⟨⟨none, outD, []⟩, fun _ _ _ => none⟩ :
                CrossLabel UnitV (fun _ => Unit) rs ts)⟩] :
              List ((ts : List Ty) × CrossLabel UnitV (fun _ => Unit) rs ts)) :=
          (TrieRelMatch.empty (R := fun ts => CrossLabelValidMatch (rs := rs) (ts := ts))).cons
            ⟨⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
        have htgtB : TrieRelMatch (f₁ := CrossTargetFlat)
            (f₂ := CrossLabel UnitV (fun _ => Unit) rs)
            (fun _ tgt j => CrossTargetValidMatch tgt j.target) 1
            (Trie.empty.insert 0 ⟨ts, (⟨0, outD, []⟩ : CrossTargetFlat ts)⟩)
            ([⟨ts, (⟨⟨none, outD, []⟩, fun _ _ _ => none⟩ :
                CrossLabel UnitV (fun _ => Unit) rs ts)⟩] :
              List ((ts : List Ty) × CrossLabel UnitV (fun _ => Unit) rs ts)) :=
          (TrieRelMatch.empty (R := fun _ tgt (j : CrossLabel UnitV (fun _ => Unit) rs _) =>
            CrossTargetValidMatch tgt j.target)).cons ⟨rfl, rfl⟩
        rw [ihb (outVD' := outD + 1) (outLD' := 0) (pb, facts) (.cons hΓ) (.cons .nil)
            (hmV.cons i64 _) ⟨.cons .nil, hmLb⟩ hb _ htgtB,
          ihk (outVD' := outD + ts.length) (outLD' := 0) (pk, facts)
            (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt]
      | _ => rfl,
    fun ⟨plan, facts⟩ c t e hΓ _ hmV _ hwf iht ihe inLE_tgt htgt => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hmV c hc)]
      cases plan with
      | node2 pt pe =>
        exact resolveBool_match_congr (resolveBool? facts (resolveEnvArg _ _ c))
          (iht (pt, facts) ht inLE_tgt htgt)
          (ihe (pe, facts) he inLE_tgt htgt)
          (congrArg₂ (· && ·) (iht (pt, _) ht inLE_tgt htgt) (ihe (pe, _) he inLE_tgt htgt))
      | _ => rfl,
    fun ⟨plan, facts⟩ j args hΓ _ hmV hlr hwf _ _ => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w₁, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_some hlk (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | jump tryInl =>
        dsimp only [validateCrossPlanFlat, validateCrossPlan]
        rw [hres]
        dsimp only
        rw [hm.2, hm.1.1, hm.1.2]
        cases tryInl <;> cases w₂.inline? facts _ _ <;> rfl
      | _ => rfl,
    fun ⟨plan, _⟩ vs' hΓ _ hmV _ hwf _ _ => by
      rw [denote_ret_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf)]
      cases plan <;> rfl,
    fun ⟨plan, _⟩ _ args hΓ _ hmV _ hwf _ _ => by
      rw [denote_exit_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf)]
      cases plan <;> rfl,
    fun ⟨plan, _⟩ _ _ _ _ _ _ _ => by
      cases plan <;> rfl,
    @fun sig _ Δ vs ls inD outD inLD _ inE inLE ⟨plan, facts⟩ bodies k
        hΓ hΔ hmV hlr hwf ihB ihK inLE_tgt htgt => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases plan with
      | group blkFacts blkInl pbs pk =>
        have hno_tgt := buildCrossTargetsFlat_valid_match (V := UnitV) (L := fun _ => Unit)
          (rs := rs) outD blkFacts sig 0
        have hno_lbl := buildCrossTargetsFlat_valid_lbl_match (rs := rs) outD blkFacts sig 0
        have htgt' := TrieRelMatch.pushTup (stripCrossTargets_match hno_tgt) htgt
        have hΔno := ctxTypes_pushTup_rev
          (buildCrossValidTargets (V := UnitV) (L := fun _ => Unit) (rs := rs) outD blkFacts sig) hΔ
        have hbody := attachCrossInlinesFlat_valid_match hΓ hΔno hmV htgt' blkInl bodies hb hno_lbl
        have hmBody := TrieRelMatch.pushTup hbody hlr.2
        have hΔbody := ctxTypes_pushTup_rev (attachCrossInlines blkInl
          (denoteB _ _ bodies vs (pushTup (buildCrossValidTargets outD blkFacts sig) ls))
          (buildCrossValidTargets outD blkFacts sig)) hΔ
        have htgtBody := TrieRelMatch.pushTup
          (stripCrossTargets_match (attachCrossInlines_tgt_right (R := CrossTargetValidMatch)
            blkInl (denoteB _ _ bodies vs (pushTup (buildCrossValidTargets outD blkFacts sig) ls))
            hno_tgt)) htgt
        exact congrArg _ (congrArg₂ (· && ·)
          (ihB (outLD' := 0) (pbs, blkFacts) hΔbody ⟨hΔbody, hmBody⟩ hb _ htgtBody)
          (ihK (outLD' := 0) (pk, facts) hΔbody ⟨hΔbody, hmBody⟩ hk _ htgtBody))
      | _ => rfl,
    fun ⟨pbs, _⟩ _ _ _ _ _ _ _ => by
      cases pbs <;> rfl,
    @fun ts _ _ _ _ _ inD outD _ _ inE _ ⟨pbs, bfs⟩ b bs hΓ _ hmV hlr hwf ih ihs inLE_tgt htgt => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      cases pbs with
      | nil => rfl
      | cons pb pbs' =>
        have hfresh := trieCtxMatch_insertFreshWith
          (fun t _ od => PVal.fresh (V := CTOptV UnitV) t none od) hmV ts outD
        rw [← insertTupEnv_mkFreshTup_eq_insertFreshWith, noneOptPVals_eq_mkFreshTup] at hfresh
        exact congrArg₂ (· && ·)
          (ih (outVD' := outD + ts.length) (outLD' := 0) (pb, bfs.headD [])
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hb inLE_tgt htgt)
          (ihs (pbs', bfs.tail) hbs inLE_tgt htgt)⟩

private theorem rewriteCrossPlanFlat_both {rs : List Ty} :
    (∀ (tf : TFlat rs) {Γ Δ vs ls inD outD inLD outLD inE inLE}
      (s : CrossPlan × List BoolFact),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CrossLabelRealMatch (rs := rs)) inLD inLE ls) →
      tf.wfCheck Γ Δ = true →
      ∀ (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts)),
        TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) =>
          CrossTargetRealMatch tgt j.target) inLD inLE_tgt ls →
      toTFlat (rewriteCrossPlan outD s.2 s.1
          (denote (PVal (CTOptV K)) (CrossLabel K KL rs) tf vs ls)) outD outLD =
        rewriteCrossPlanFlat inD inE inLD inLE inLE_tgt outD outLD s.2 s.1 tf) ∧
    (∀ {sig : List (List Ty)} (tb : TBlocks rs sig)
      {Γ Δ vs ls inD outD inLD outLD inE inLE}
      (sb : CrossPlanB × List (List BoolFact)),
      CtxTypes Γ vs → CtxTypes Δ ls → TrieCtxMatch inD inE vs →
      (CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CrossLabelRealMatch (rs := rs)) inLD inLE ls) →
      tb.wfCheck Γ Δ = true →
      ∀ (inLE_tgt : Trie ((ts : List Ty) × CrossTargetFlat ts)),
        TrieRelMatch (fun _ tgt (j : CrossLabel K KL rs _) =>
          CrossTargetRealMatch tgt j.target) inLD inLE_tgt ls →
      toTBlocks (rewriteCrossPlanB outD sb.2 sb.1
          (denoteB (PVal (CTOptV K)) (CrossLabel K KL rs) tb vs ls)) outD outLD =
        rewriteCrossPlanFlatB inD inE inLD inLE inLE_tgt outD outLD sb.2 sb.1 tb) := by
  refine relSim_mutual
    (S := CrossPlan × List BoolFact) (SB := CrossPlanB × List (List BoolFact))
    (LR := fun Δ inLD inLE ls =>
      CtxTypes Δ ls ∧ TrieRelMatch (fun _ => CrossLabelRealMatch (rs := rs)) inLD inLE ls) ⟨
    @fun ts _ _ _ _ inD outD _ outLD inE _ ⟨plan, facts⟩ op k hΓ _ hmV hlr hwf ih
        inLE_tgt htgt => by
      obtain ⟨ha, hk⟩ := wf_let hwf
      rw [denote_let_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV op.args ha)]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases pcStep ⟨op.code, resolveEnvArgs inD inE op.args⟩ facts outD with
        | elim res =>
          exact ih (outVD' := outD) (outLD' := outLD) (pk, facts)
            (ctxTypes_pushTup_rev res hΓ) (trieCtxMatch_insertTupEnv hmV res) hlr hk inLE_tgt htgt
        | emit op' wrap =>
          dsimp only
          cases toRealOp? op' with
          | none => rfl
          | some rop' =>
            exact congrArg (TFlat.let_ ⟨rop'.code, idxArgs outD rop'.args⟩)
              (ih (outVD' := outD + ts.length) (outLD' := outLD) (pk, facts)
                (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk
                inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ sym k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      cases plan with
      | node1 pk =>
        exact congrArg (TFlat.roAddr sym)
          (ih (outVD' := _ + 1) (pk, facts) (.cons hΓ) (hmV.cons i64 _) hlr (wf_roAddr hwf)
            inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ sym k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      cases plan with
      | node1 pk =>
        exact congrArg (TFlat.fnAddr sym)
          (ih (outVD' := _ + 1) (pk, facts) (.cons hΓ) (hmV.cons i64 _) hlr (wf_fnAddr hwf)
            inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ t a k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨ha, hk⟩ := wf_load hwf
      rw [denote_load_some (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases toRealArg? (pOut (resolveEnvArg _ _ a)) with
        | none => rfl
        | some ra =>
          exact congrArg (TFlat.load t (idxArg _ ra))
            (ih (outVD' := _ + 1) (pk, facts) (.cons hΓ) (hmV.cons t _) hlr hk inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ v a k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨hv, ha, hk⟩ := wf_store hwf
      rw [denote_store_some (denoteArg_eq_some_resolveEnvArg hΓ hmV v hv)
        (denoteArg_eq_some_resolveEnvArg hΓ hmV a ha)]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases toRealArg? (pOut (resolveEnvArg _ _ v)) with
        | none => rfl
        | some _ =>
          cases toRealArg? (pOut (resolveEnvArg _ _ a)) with
          | none => rfl
          | some _ => exact congrArg (TFlat.store _ _) (ih (pk, facts) hΓ hmV hlr hk inLE_tgt htgt)
      | _ => rfl,
    @fun _ _ _ _ _ _ _ _ _ _ _ hint ⟨plan, facts⟩ _ bs args k hΓ _ hmV hlr hwf ih inLE_tgt
        htgt => by
      obtain ⟨ha, hk⟩ := wf_call hwf
      rw [denote_call_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases toRealArgs? (tupPOut (resolveEnvArgs _ _ args)) with
        | none => rfl
        | some _ =>
          exact congrArg (TFlat.call _ bs _ · hint)
            (ih (outVD' := _ + bs.length) (pk, facts) (ctxTypes_pushTup_rev _ hΓ)
              (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ _ bs idx args k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨hi, ha, hk⟩ := wf_callTable hwf
      rw [denote_callTable_some (denoteArg_eq_some_resolveEnvArg hΓ hmV idx hi)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases toRealArg? (pOut (resolveEnvArg _ _ idx)) with
        | none => rfl
        | some _ =>
          cases toRealArgs? (tupPOut (resolveEnvArgs _ _ args)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.callTable _ bs _ _)
              (ih (outVD' := _ + bs.length) (pk, facts) (ctxTypes_pushTup_rev _ hΓ)
                (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ fn bs args k hΓ _ hmV hlr hwf ih inLE_tgt htgt => by
      obtain ⟨hf, ha, hk⟩ := wf_callInd hwf
      rw [denote_callInd_some (denoteArg_eq_some_resolveEnvArg hΓ hmV fn hf)
        (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | node1 pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases toRealArg? (pOut (resolveEnvArg _ _ fn)) with
        | none => rfl
        | some _ =>
          cases toRealArgs? (tupPOut (resolveEnvArgs _ _ args)) with
          | none => rfl
          | some _ =>
            exact congrArg (TFlat.callInd _ bs _)
              (ih (outVD' := _ + bs.length) (pk, facts) (ctxTypes_pushTup_rev _ hΓ)
                (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt)
      | _ => rfl,
    @fun _ _ _ _ _ outD _ outLD _ _ ⟨plan, facts⟩ size align ts body k hΓ _ hmV hlr hwf ihb ihk
        inLE_tgt htgt => by
      obtain ⟨hb, hk⟩ := wf_stackalloc hwf
      dsimp only [denote]
      cases plan with
      | node2 pb pk =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat, toTFlat]
        have hmLb : TrieRelMatch (f₁ := CrossLabelFlat K rs) (f₂ := CrossLabel K KL rs)
            (fun ts => CrossLabelRealMatch (rs := rs) (ts := ts)) 1
            (Trie.empty.insert 0 ⟨ts, (⟨⟨0, outD, []⟩, none⟩ : CrossLabelFlat K rs ts)⟩)
            ([⟨ts, (⟨⟨some 0, outD, []⟩, fun _ _ _ => none⟩ : CrossLabel K KL rs ts)⟩] :
              List ((ts : List Ty) × CrossLabel K KL rs ts)) :=
          (TrieRelMatch.empty (R := fun ts => CrossLabelRealMatch (rs := rs) (ts := ts))).cons
            ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ => trivial⟩
        have htgtB : TrieRelMatch (f₁ := CrossTargetFlat) (f₂ := CrossLabel K KL rs)
            (fun _ tgt j => CrossTargetRealMatch tgt j.target) 1
            (Trie.empty.insert 0 ⟨ts, (⟨0, outD, []⟩ : CrossTargetFlat ts)⟩)
            ([⟨ts, (⟨⟨some 0, outD, []⟩, fun _ _ _ => none⟩ : CrossLabel K KL rs ts)⟩] :
              List ((ts : List Ty) × CrossLabel K KL rs ts)) :=
          (TrieRelMatch.empty (R := fun _ tgt (j : CrossLabel K KL rs _) =>
            CrossTargetRealMatch tgt j.target)).cons ⟨rfl, rfl, rfl⟩
        exact congr
          (congrArg (TFlat.stackalloc size align ts)
            (ihb (outVD' := outD + 1) (outLD' := 1) (pb, facts) (.cons hΓ) (.cons .nil)
              (hmV.cons i64 _) ⟨.cons .nil, hmLb⟩ hb _ htgtB))
          (ihk (outVD' := outD + ts.length) (outLD' := outLD) (pk, facts)
            (ctxTypes_pushTup_rev _ hΓ) (trieCtxMatch_insertTupEnv hmV _) hlr hk inLE_tgt htgt)
      | _ => rfl,
    fun ⟨plan, facts⟩ c t e hΓ _ hmV _ hwf iht ihe inLE_tgt htgt => by
      obtain ⟨hc, ht, he⟩ := wf_jnz hwf
      rw [denote_jnz_some (denoteArg_eq_some_resolveEnvArg hΓ hmV c hc)]
      cases plan with
      | node2 pt pe =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases resolveBool? facts (resolveEnvArg _ _ c) with
        | some b =>
          cases b with
          | true => exact iht (pt, facts) ht inLE_tgt htgt
          | false => exact ihe (pe, facts) he inLE_tgt htgt
        | none =>
          cases toRealArg? (pOut (resolveEnvArg _ _ c)) with
          | none => rfl
          | some _ =>
            exact congrArg₂ (TFlat.jnz _) (iht (pt, _) ht inLE_tgt htgt)
              (ihe (pe, _) he inLE_tgt htgt)
      | _ => rfl,
    @fun _ _ _ _ _ inD outD _ outLD inE _ ⟨plan, facts⟩ j args hΓ _ hmV hlr hwf _ _ => by
      obtain ⟨hj, ha⟩ := wf_jump hwf
      obtain ⟨w₁, w₂, hres, hlk, hm⟩ := TrieRelMatch.resolveLabel_rel hlr.1 hlr.2 hj
      rw [denote_jump_some hlk (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args ha)]
      cases plan with
      | jump tryInl =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        rw [hres]
        cases tryInl with
        | false =>
          dsimp only [Bool.false_eq_true, ↓reduceIte]
          rw [hm.1.1]; cases tupPOutReal? _ <;> rfl
        | true =>
          dsimp only [↓reduceIte]
          have hi := hm.2 facts outD outLD
            (toPVals (resolveBoolArgs facts (resolveEnvArgs inD inE args (fun _ => .imm default))))
          cases h1 : inlineHeadEmitFlat w₁ facts _ _ _ <;>
            cases h2 : w₂.inline? facts _ _ <;>
            rw [h1, h2] at hi
          · rw [hm.1.1]; cases tupPOutReal? _ <;> rfl
          · cases hi
          · cases hi
          · exact hi.symm
      | _ => rfl,
    fun ⟨plan, facts⟩ vs' hΓ _ hmV _ hwf _ _ => by
      rw [denote_ret_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV vs' hwf)]
      cases plan with
      | leaf =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases tupPOutReal? (resolveBoolArgs facts (resolveEnvArgs _ _ vs')) <;> rfl
      | _ => rfl,
    fun ⟨plan, facts⟩ _ args hΓ _ hmV _ hwf _ _ => by
      rw [denote_exit_some (denoteArgs_eq_some_resolveEnvArgs hΓ hmV args hwf)]
      cases plan with
      | leaf =>
        dsimp only [rewriteCrossPlan, rewriteCrossPlanFlat]
        cases tupPOutReal? (resolveBoolArgs facts (resolveEnvArgs _ _ args)) <;> rfl
      | _ => rfl,
    fun ⟨plan, _⟩ _ _ _ _ _ _ _ => by
      cases plan <;> rfl,
    @fun sig _ Δ vs ls inD outD inLD outLD inE inLE ⟨plan, facts⟩ bodies k
        hΓ hΔ hmV hlr hwf ihB ihK inLE_tgt htgt => by
      obtain ⟨hb, hk⟩ := wf_group hwf
      cases plan with
      | group blkFacts blkInl pbs pk =>
        have hno_lbl := buildCrossTargetsFlat_real_match (rs := rs) outD blkFacts sig outLD
        have hno_tgt := TRel.mono (fun _ _ _ h => h.1) hno_lbl
        have htgt' := TrieRelMatch.pushTup (stripCrossTargets_match hno_tgt) htgt
        have hΔno := ctxTypes_pushTup_rev
          (buildCrossTargets outD blkFacts (Tup.levels sig outLD)) hΔ
        have hbody := attachCrossInlinesFlat_real_match hΓ hΔno hmV htgt' blkInl bodies hb hno_lbl
        have hmBody := TrieRelMatch.pushTup hbody hlr.2
        have hΔbody := ctxTypes_pushTup_rev (attachCrossInlines blkInl
          (denoteB _ _ bodies vs (pushTup (buildCrossTargets outD blkFacts
            (Tup.levels sig outLD)) ls))
          (buildCrossTargets outD blkFacts (Tup.levels sig outLD))) hΔ
        have htgtBody := TrieRelMatch.pushTup
          (stripCrossTargets_match (attachCrossInlines_tgt_right (R := CrossTargetRealMatch)
            blkInl (denoteB _ _ bodies vs (pushTup (buildCrossTargets outD blkFacts
              (Tup.levels sig outLD)) ls)) hno_tgt))
          htgt
        exact congrArg₂ TFlat.group
          (ihB (outLD' := outLD + sig.length) (pbs, blkFacts) hΔbody ⟨hΔbody, hmBody⟩ hb _ htgtBody)
          (ihK (outLD' := outLD + sig.length) (pk, facts) hΔbody ⟨hΔbody, hmBody⟩ hk _ htgtBody)
      | _ => rfl,
    @fun _ _ _ _ _ _ _ outLD _ _ ⟨pbs, _⟩ _ _ _ _ _ _ _ => by
      cases pbs with
      | nil => rfl
      | cons _ _ => exact toTBlocks_mkCrossHltBlocks [] _ outLD,
    @fun ts sig _ _ _ _ inD outD _ outLD inE _ ⟨pbs, bfs⟩ b bs
        hΓ _ hmV hlr hwf ih ihs inLE_tgt htgt => by
      obtain ⟨hb, hbs⟩ := wf_cons hwf
      cases pbs with
      | nil => exact toTBlocks_mkCrossHltBlocks (ts :: sig) outD outLD
      | cons pb pbs' =>
        have hfresh := trieCtxMatch_insertFreshWith
          (fun t _ od => PVal.fresh (V := CTOptV K) t (some od) od) hmV ts outD
        rw [← insertTupEnv_mkFreshTup_eq_insertFreshWith,
          freshOptPVals_levels_eq_mkFreshTup] at hfresh
        exact congrArg₂ TBlocks.cons
          (ih (outVD' := outD + ts.length) (outLD' := outLD) (pb, bfs.headD [])
            (ctxTypes_pushTup_rev _ hΓ) hfresh hlr hb inLE_tgt htgt)
          (ihs (pbs', bfs.tail) hbs inLE_tgt htgt)⟩

public section

/-- Exact `TFlat` equivalence for `crossWithPlanFlat` under `wfCheck = true`. -/
theorem crossWithPlanFlat_eq {as rs : List Ty} (plan : CrossPlan) (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    crossWithPlanFlat as plan tf =
      reifyFunc (Func.crossWithPlan plan (denoteFunc (as := as) tf)) := by
  dsimp only [crossWithPlanFlat, Func.crossWithPlan, denoteFunc, reifyFunc]
  have hmUnit := trieCtxMatch_initEnv
    (fun {t} (_ : K t) next => PVal.fresh (V := CTOptV UnitV) t (some ()) next) as
  rw [tupFreshUnitOpt_pval_eq] at hmUnit
  have hval := validateCrossPlanFlat_both.1 tf (_outLD := 0) (outD := as.length) (plan, [])
    (ctxTypes_pushTup_rev (freshOptPVals as (Tup.units as) 0) .nil) .nil hmUnit
    ⟨.nil, TrieRelMatch.empty (fun _ => CrossLabelValidMatch (rs := rs))⟩ hwf
    .empty (TrieRelMatch.empty _)
  dsimp only at hval
  rw [hval]
  by_cases hval' : validateCrossPlan as.length [] plan
      (denote (PVal (CTOptV UnitV)) (CrossLabel UnitV (fun _ => Unit) rs) tf
        (pushTup (freshOptPVals as (Tup.units as) 0) []) []) = true
  · simp only [hval', ↓reduceIte]
    have hmK := trieCtxMatch_initEnv
      (fun {t} (x : K t) next => PVal.fresh (V := CTOptV K) t (some x) next) as
    rw [tupFreshSomeOpt_pval_eq] at hmK
    have hrw := rewriteCrossPlanFlat_both.1 tf (outD := as.length) (outLD := 0) (plan, [])
      (ctxTypes_pushTup_rev (freshOptPVals as (Tup.levels as 0) 0) .nil) .nil hmK
      ⟨.nil, TrieRelMatch.empty (fun _ => CrossLabelRealMatch (rs := rs))⟩ hwf
      .empty (TrieRelMatch.empty _)
    exact hrw.symm
  · simp only [hval', Bool.false_eq_true, ↓reduceIte]
    exact (reifyFunc_denoteFunc_eq tf hwf).symm

/-- Exact `TFlat` equivalence for `crossOptOnceFlat` under `wfCheck = true`. -/
theorem crossOptOnceFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    crossOptOnceFlat as tf = reifyFunc (Func.crossOptOnce (denoteFunc (as := as) tf)) := by
  dsimp only [crossOptOnceFlat, Func.crossOptOnce]
  rw [reifyFunc_denoteFunc_eq tf hwf]
  exact crossWithPlanFlat_eq (planCrossOpt as tf) tf hwf

/-- Exact `TFlat` equivalence for `pathCondOptFlat` under `wfCheck = true`. -/
theorem pathCondOptFlat_eq {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    pathCondOptFlat as tf = reifyFunc (Func.pathCondOpt (denoteFunc (as := as) tf)) := by
  unfold Func.pathCondOpt
  change (if tflatHasGroup tf = true then _ else _) =
    reifyFunc (if tflatHasGroup (reifyFunc (denoteFunc (as := as) tf)) = true then _ else _)
  rw [reifyFunc_denoteFunc_eq tf hwf]
  by_cases hg : tflatHasGroup tf = true
  · rw [ite_eq_left hg, ite_eq_left hg]
    have h1 := crossOptOnceFlat_eq tf hwf
    have hwf1 : (Func.crossOptOnce (denoteFunc (as := as) tf)).Wf :=
      Func.crossOptOnce_wf (denoteFunc (as := as) tf)
    have hwfFlat : (crossOptOnceFlat as tf).wfCheck (pushTypes as []) [] = true := by
      rw [h1]; exact PassFlatKit.reifyFunc_wfCheck hwf1
    have h2 := crossOptOnceFlat_eq (crossOptOnceFlat as tf) hwfFlat
    rw [h2, h1]
    exact congrArg reifyFunc (congrArg Func.crossOptOnce (Func.renorm_eq_self hwf1))
  · rw [ite_eq_right hg, ite_eq_right hg]
    exact pathCondCoreFlat_eq tf hwf

flat_pass_corollaries pathCondOptFlat, Func.pathCondOpt, Func.pathCondOpt_wf,
  pathCondOptFlat_eq, denoteFunc_pathCondOptFlat, pathCondOptFlat_wfCheck,
  pathCondOptFlatFn, pathCondOptFlatFn_toFn, pathCondOptFlatFn_wfCheck

/-- Exact `TFlat` equivalence for `pathCondOptFlatWith` under `wfCheck = true`. -/
theorem pathCondOptFlatWith_eq (plans? : Option (CrossPlan × CrossPlan))
    {as rs : List Ty} (tf : TFlat rs)
    (hwf : tf.wfCheck (pushTypes as []) [] = true) :
    pathCondOptFlatWith plans? as tf =
      reifyFunc (Func.pathCondOptWith plans? (denoteFunc (as := as) tf)) := by
  unfold Func.pathCondOptWith
  cases plans? with
  | none => exact pathCondOptFlat_eq tf hwf
  | some ps =>
    rcases ps with ⟨p1, p2⟩
    change (if tflatHasGroup tf = true then _ else _) =
      reifyFunc (if tflatHasGroup (reifyFunc (denoteFunc (as := as) tf)) = true then _ else _)
    rw [reifyFunc_denoteFunc_eq tf hwf]
    by_cases hg : tflatHasGroup tf = true
    · rw [ite_eq_left hg, ite_eq_left hg]
      have h1 := crossWithPlanFlat_eq p1 tf hwf
      have hwf1 : (Func.crossWithPlan p1 (denoteFunc (as := as) tf)).Wf :=
        Func.crossWithPlan_wf p1 (Func.wf_of_denote (as := as) tf rfl)
      have hwfFlat : (crossWithPlanFlat as p1 tf).wfCheck (pushTypes as []) [] = true := by
        rw [h1]; exact PassFlatKit.reifyFunc_wfCheck hwf1
      have h2 := crossWithPlanFlat_eq p2 (crossWithPlanFlat as p1 tf) hwfFlat
      rw [h2, h1]
    · rw [ite_eq_right hg, ite_eq_right hg]
      exact pathCondCoreFlat_eq tf hwf

flat_pass_corollaries_pre plans? : Option (CrossPlan × CrossPlan),
  pathCondOptFlatWith, Func.pathCondOptWith, Func.pathCondOptWith_wf,
  pathCondOptFlatWith_eq, denoteFunc_pathCondOptFlatWith, pathCondOptFlatWith_wfCheck

end

end OptFlatPathCond
end LeanQbe.T
