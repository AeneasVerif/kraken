/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Hare.Compile
public import LeanQbe.T.Frontend.Hare.Wf
public import LeanQbe.T.LinkRec
import LeanQbe.T.Frontend.Hare.CompileWf

/-!
# Acyclicity, Exit Hygiene, and Symbol Uniqueness of `Hare.Compile` (`Hare.CompileCalls`)

Proves unconditionally (`<= std3`, `0` sorry):
- `Func.toFn_callsOk`: every well-formed Hare `Func` compiles with `callsOk [] ["hare_abort"]`.
- `ClosedModule.toT_namesNodup`: every compiled `ClosedModule.toT` has unique function names.
- `ClosedModule.toT_callsOk`: every compiled function in `ClosedModule.toT` only calls earlier
  module functions at exact flattened signatures and exits only to `"hare_abort"`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.Hare

open LeanQbe.T (Ty Arg Tup TRel Member Sym SigEntry Fn)

public section

private abbrev UV : Ty → Type := fun _ => Unit
private abbrev UL : List Ty → Type := fun _ => Unit

private abbrev DeferCallsOk {rs : List Ty} (allowed : List SigEntry) (exits : List Sym)
    (d : QExpr UV UL rs → QExpr UV UL rs) : Prop :=
  ∀ e, e.callsOk allowed exits → (d e).callsOk allowed exits

/-! ## 1. `callsOk` Monotonicity & Emitter Preservation -/

section CallsOkLemmas

mutual
  private theorem expr_callsOk_mono {a₁ a₂ : List SigEntry} {ex : List Sym}
      (ha : ∀ s ∈ a₁, s ∈ a₂) {rs : List Ty} :
      ∀ (e : QExpr UV UL rs), e.callsOk a₁ ex → e.callsOk a₂ ex
    | .let_ _ k, h => expr_callsOk_mono ha (k _) h
    | .roAddr _ k, h | .fnAddr _ k, h => expr_callsOk_mono ha (k ()) h
    | .load _ _ k, h => expr_callsOk_mono ha (k ()) h
    | .store _ _ k, h => expr_callsOk_mono ha k h
    | .call _ _ k _, ⟨hm, hk⟩ => ⟨ha _ hm, expr_callsOk_mono ha (k _) hk⟩
    | .callTable _ _ _ k, ⟨hm, hk⟩ => ⟨fun f hf => ha _ (hm f hf), expr_callsOk_mono ha (k _) hk⟩
    | .callInd _ _ k, h => expr_callsOk_mono ha (k _) h
    | .stackalloc _ _ body k, ⟨hb, hk⟩ =>
        ⟨expr_callsOk_mono ha (body () ()) hb, expr_callsOk_mono ha (k _) hk⟩
    | .jnz _ t e, ⟨ht, he⟩ => ⟨expr_callsOk_mono ha t ht, expr_callsOk_mono ha e he⟩
    | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
    | .exit _ _, h => h
    | .group bodies k, ⟨hb, hk⟩ =>
        ⟨blocks_callsOk_mono ha (bodies _) hb, expr_callsOk_mono ha (k _) hk⟩

  private theorem blocks_callsOk_mono {a₁ a₂ : List SigEntry} {ex : List Sym}
      (ha : ∀ s ∈ a₁, s ∈ a₂) {rs : List Ty} :
      ∀ {sig : List (List Ty)} (bs : LeanQbe.T.Blocks UV UL rs sig),
        bs.callsOk a₁ ex → bs.callsOk a₂ ex
    | [], .nil, _ => trivial
    | _ :: _, .cons b bs, h =>
        ⟨expr_callsOk_mono ha (b _) h.1, blocks_callsOk_mono ha bs h.2⟩
end

variable {rs : List Ty} (allowed : List SigEntry) (exits : List Sym)

private theorem withJoin_callsOk {t : HareTy}
    {k : HVar UV t → QExpr UV UL rs}
    {b : (HVar UV t → QExpr UV UL rs) → QExpr UV UL rs}
    (hk : ∀ x, (k x).callsOk allowed exits)
    (hb : (b (fun v => .jump () v)).callsOk allowed exits) :
    (withJoin t k b).callsOk allowed exits :=
  ⟨⟨hk _, trivial⟩, hb⟩

private theorem withJoinUnit_callsOk {n : QExpr UV UL rs}
    {b : QExpr UV UL rs → QExpr UV UL rs}
    (hn : n.callsOk allowed exits) (hb : (b (.jump (ts := []) () ())).callsOk allowed exits) :
    (withJoinUnit n b).callsOk allowed exits :=
  ⟨⟨hn, trivial⟩, hb⟩

private theorem withJoinBool2_callsOk {e f : QExpr UV UL rs}
    {b : QExpr UV UL rs → QExpr UV UL rs → QExpr UV UL rs}
    (he : e.callsOk allowed exits) (hf : f.callsOk allowed exits)
    (hb : (b (.jump (ts := []) () ()) (.jump (ts := []) () ())).callsOk allowed exits) :
    (withJoinBool2 e f b).callsOk allowed exits :=
  ⟨⟨he, hf, trivial⟩, hb⟩

private theorem emitAddOff_callsOk {b : Arg UV qi64} (off : Nat)
    {k : Arg UV qi64 → QExpr UV UL rs} (hk : ∀ a, (k a).callsOk allowed exits) :
    (emitAddOff b off k).callsOk allowed exits := by
  unfold emitAddOff
  split <;> exact hk _

private theorem emitIntWidthCast_callsOk (signed : Bool) (m n : Nat) (x : Arg UV (.bits m))
    {k : Arg UV (.bits n) → QExpr UV UL rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitIntWidthCast signed m n x k).callsOk allowed exits := by
  unfold emitIntWidthCast
  split
  · exact hk _
  · split <;> exact hk _

private theorem emitShiftRaw_callsOk (isLeft : Bool) (lt : IntTy) (a c : Arg UV lt.toQbeTy)
    {k : Arg UV lt.toQbeTy → QExpr UV UL rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitShiftRaw isLeft lt a c k).callsOk allowed exits :=
  hk _

private theorem emitShift_callsOk (isLeft : Bool) (lt rt : IntTy)
    (a : Arg UV lt.toQbeTy) (b : Arg UV rt.toQbeTy)
    {k : Arg UV lt.toQbeTy → QExpr UV UL rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitShift isLeft lt rt a b k).callsOk allowed exits := by
  unfold emitShift
  split
  · refine withJoin_callsOk allowed exits (fun r => hk r.1) ?_
    exact ⟨emitIntWidthCast_callsOk allowed exits false rt.width lt.width _ fun _ =>
        emitShiftRaw_callsOk allowed exits (!isLeft) lt a _ (fun _ => trivial),
      emitIntWidthCast_callsOk allowed exits false rt.width lt.width _ fun _ =>
        emitShiftRaw_callsOk allowed exits isLeft lt a _ (fun _ => trivial)⟩
  · exact emitIntWidthCast_callsOk allowed exits false rt.width lt.width b fun _ =>
      emitShiftRaw_callsOk allowed exits isLeft lt a _ hk

private theorem emitUnOp_callsOk {a b : HareTy} (op : UnOp a b) (x : HVar UV a)
    {k : HVar UV b → QExpr UV UL rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitUnOp op x k).callsOk allowed exits := by
  cases op <;> exact hk _

private theorem emitBinOp_callsOk {a b c : HareTy} (op : BinOp a b c)
    (x : HVar UV a) (y : HVar UV b)
    {k : HVar UV c → QExpr UV UL rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitBinOp op x y k).callsOk allowed exits := by
  cases op with
  | shl lt rt => exact emitShift_callsOk allowed exits true lt rt x.1 y.1 fun r => hk (r, ())
  | shr lt rt => exact emitShift_callsOk allowed exits false lt rt x.1 y.1 fun r => hk (r, ())
  | _ => exact hk _

private theorem emitTaggedNarrow_callsOk (hex : hareAbortSym ∈ exits) :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      (x : Tup (Arg UV) (HareTy.toQbeTysTagged ts))
      {k : HVar UV t → QExpr UV UL rs},
      (∀ r, (k r).callsOk allowed exits) →
      (emitTaggedNarrow m x k).callsOk allowed exits
  | [_], _, .here, _, _, hk => hk _
  | [_], _, .there m, _, _, _ => nomatch m
  | _ :: _ :: _, _, .here, (_, _), _, hk => ⟨hk _, hex⟩
  | _ :: _ :: _, _, .there m, (_, _), _, hk => ⟨hex, emitTaggedNarrow_callsOk hex m _ hk⟩

private theorem emitCastOp_callsOk (hex : hareAbortSym ∈ exits) {a b : HareTy} (op : CastOp a b)
    (x : HVar UV a) {k : HVar UV b → QExpr UV UL rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitCastOp op x k).callsOk allowed exits := by
  cases op with
  | intCast src dst =>
      exact emitIntWidthCast_callsOk allowed exits src.isSigned src.width dst.width x.1
        fun r => hk (r, ())
  | nullableToPtr _ => exact ⟨hex, hk _⟩
  | taggedNarrow m => exact emitTaggedNarrow_callsOk allowed exits hex m x hk
  | _ => exact hk _

private theorem emitIsType_callsOk :
    ∀ {ts : List HareTy} {t : HareTy} (m : Member t ts)
      (x : Tup (Arg UV) (HareTy.toQbeTysTagged ts))
      {k : Arg UV .bool → QExpr UV UL rs},
      (∀ r, (k r).callsOk allowed exits) →
      (emitIsType m x k).callsOk allowed exits
  | [_], _, .here, _, _, hk => hk _
  | [_], _, .there m, _, _, _ => nomatch m
  | _ :: _ :: _, _, .here, (_, _), _, hk => hk _
  | _ :: _ :: _, _, .there m, (_, _), _, hk =>
      withJoin_callsOk allowed exits (fun r => hk r.1)
        ⟨trivial, emitIsType_callsOk m _ (fun _ => trivial)⟩

mutual
  private theorem emitEqBranch_callsOk :
      ∀ (t : HareTy) (x : HVar UV t) (pat : Val t) {e n : QExpr UV UL rs},
        e.callsOk allowed exits → n.callsOk allowed exits →
        (emitEqBranch t x pat e n).callsOk allowed exits
    | .int _, _, _, _, _, he, hn => ⟨he, hn⟩
    | .bool, _, pat, _, _, he, hn => by cases pat <;> exact ⟨‹_›, ‹_›⟩
    | .rune, _, _, _, _, he, hn => ⟨he, hn⟩
    | .void, _, (), _, _, he, _ => he
    | .done, _, (), _, _, he, _ => he
    | .never, _, pat, _, _, _, _ => nomatch pat
    | .null, _, (), _, _, he, _ => he
    | .ptr _, _, _, _, _, he, hn => ⟨he, hn⟩
    | .nullablePtr _, _, _, _, _, he, hn => ⟨he, hn⟩
    | .slice _, _, _, _, _, he, hn => ⟨⟨⟨he, hn⟩, hn⟩, hn⟩
    | .err t, x, pat, _, _, he, hn => emitEqBranch_callsOk t x pat he hn
    | .alias _ t, x, pat, _, _, he, hn => emitEqBranch_callsOk t x pat he hn
    | .tuple ts, x, pat, _, _, he, hn => emitEqBranchTuple_callsOk ts x pat he hn
    | .struct _ _ fs, x, pat, _, _, he, hn => emitEqBranchStruct_callsOk fs x pat he hn
    | .tagged ms, x, pat, _, _, he, hn => emitEqBranchTagged_callsOk ms x pat he hn

  private theorem emitEqBranchTuple_callsOk :
      ∀ (ts : List HareTy) (x : Tup (Arg UV) (HareTy.toQbeTysList ts)) (pat : ValTuple ts)
        {e n : QExpr UV UL rs}, e.callsOk allowed exits → n.callsOk allowed exits →
        (emitEqBranchTuple ts x pat e n).callsOk allowed exits
    | [], (), (), _, _, he, _ => he
    | hd :: tl, _, (p, ps), _, _, he, hn =>
        emitEqBranch_callsOk hd _ p (emitEqBranchTuple_callsOk tl _ ps he hn) hn

  private theorem emitEqBranchStruct_callsOk :
      ∀ (fs : StructFields) (x : Tup (Arg UV) (HareTy.toQbeTysFields fs)) (pat : ValStruct fs)
        {e n : QExpr UV UL rs}, e.callsOk allowed exits → n.callsOk allowed exits →
        (emitEqBranchStruct fs x pat e n).callsOk allowed exits
    | [], (), (), _, _, he, _ => he
    | (_, hd) :: tl, _, (p, ps), _, _, he, hn =>
        emitEqBranch_callsOk hd _ p (emitEqBranchStruct_callsOk tl _ ps he hn) hn

  private theorem emitEqBranchTagged_callsOk :
      ∀ (ms : List HareTy) (x : Tup (Arg UV) (HareTy.toQbeTysTagged ms)) (pat : ValTagged ms)
        {e n : QExpr UV UL rs}, e.callsOk allowed exits → n.callsOk allowed exits →
        (emitEqBranchTagged ms x pat e n).callsOk allowed exits
    | [], (), pat, _, _, _, _ => nomatch pat
    | [t], x, .inl p, _, _, he, hn => emitEqBranch_callsOk t x p he hn
    | [_], _, .inr e, _, _, _, _ => nomatch e
    | hd :: _ :: _, (_, _), .inl p, _, _, he, hn =>
        ⟨emitEqBranch_callsOk hd _ p he hn, hn⟩
    | _ :: u :: ms, (_, _), .inr r, _, _, he, hn =>
        ⟨hn, emitEqBranchTagged_callsOk (u :: ms) _ r he hn⟩
end

mutual
  private theorem emitLoadHare_callsOk :
      ∀ (t : HareTy) (a : Arg UV qi64) {k : HVar UV t → QExpr UV UL rs},
        (∀ v, (k v).callsOk allowed exits) → (emitLoadHare t a k).callsOk allowed exits
    | .int _, _, _, hk => hk _
    | .bool, _, _, hk => hk _
    | .rune, _, _, hk => hk _
    | .void, _, _, hk => hk _
    | .done, _, _, hk => hk _
    | .never, _, _, _ => trivial
    | .null, _, _, hk => hk _
    | .ptr _, _, _, hk => hk _
    | .nullablePtr _, _, _, hk => hk _
    | .slice _, _, _, hk => hk _
    | .err t, a, _, hk => emitLoadHare_callsOk t a hk
    | .alias _ t, a, _, hk => emitLoadHare_callsOk t a hk
    | .tuple ts, a, _, hk => emitLoadTuple_callsOk 0 ts a hk
    | .struct _ pk fs, a, _, hk => emitLoadStruct_callsOk pk 0 fs a hk
    | .tagged ms, a, _, hk =>
        withJoin_callsOk allowed exits hk (emitLoadTagged_callsOk ms a _ (fun _ => trivial))

  private theorem emitLoadTuple_callsOk :
      ∀ (cursor : Nat) (ts : List HareTy) (a : Arg UV qi64)
        {k : Tup (Arg UV) (HareTy.toQbeTysList ts) → QExpr UV UL rs},
        (∀ v, (k v).callsOk allowed exits) → (emitLoadTuple a cursor ts k).callsOk allowed exits
    | _, [], _, _, hk => hk ()
    | cursor, hd :: tl, a, _, hk =>
        let off := alignUp cursor hd.align
        emitAddOff_callsOk allowed exits off fun ea =>
          emitLoadHare_callsOk hd ea fun v =>
            emitLoadTuple_callsOk (off + hd.byteSize) tl a fun vs => hk (tupAppend v vs)

  private theorem emitLoadStruct_callsOk :
      ∀ (packed : Bool) (cursor : Nat) (fs : StructFields) (a : Arg UV qi64)
        {k : Tup (Arg UV) (HareTy.toQbeTysFields fs) → QExpr UV UL rs},
        (∀ v, (k v).callsOk allowed exits) →
        (emitLoadStruct packed a cursor fs k).callsOk allowed exits
    | _, _, [], _, _, hk => hk ()
    | packed, cursor, (_, hd) :: tl, a, _, hk =>
        let off := if packed then cursor else alignUp cursor hd.align
        emitAddOff_callsOk allowed exits off fun ea =>
          emitLoadHare_callsOk hd ea fun v =>
            emitLoadStruct_callsOk packed (off + hd.byteSize) tl a fun vs => hk (tupAppend v vs)

  private theorem emitLoadTagged_callsOk :
      ∀ (ms : List HareTy) (a : Arg UV qi64) (tag : Arg UV qi32)
        {k : Tup (Arg UV) (HareTy.toQbeTysTagged ms) → QExpr UV UL rs},
        (∀ v, (k v).callsOk allowed exits) →
        (emitLoadTagged a tag ms k).callsOk allowed exits
    | [], _, _, _, _ => trivial
    | [t], _, _, _, hk =>
        ⟨emitAddOff_callsOk allowed exits _ fun ea => emitLoadHare_callsOk t ea hk, trivial⟩
    | hd :: u :: ms, a, tag, _, hk =>
        ⟨emitAddOff_callsOk allowed exits _ fun ea => emitLoadHare_callsOk hd ea (fun _ => hk _),
          emitLoadTagged_callsOk (u :: ms) a tag (fun _ => hk _)⟩
end

mutual
  private theorem emitStoreHare_callsOk :
      ∀ (t : HareTy) (a : Arg UV qi64) (v : HVar UV t) {k : QExpr UV UL rs},
        k.callsOk allowed exits → (emitStoreHare t a v k).callsOk allowed exits
    | .int _, _, _, _, hk => hk
    | .bool, _, _, _, hk => hk
    | .rune, _, _, _, hk => hk
    | .void, _, _, _, hk => hk
    | .done, _, _, _, hk => hk
    | .never, _, _, _, _ => trivial
    | .null, _, _, _, hk => hk
    | .ptr _, _, _, _, hk => hk
    | .nullablePtr _, _, _, _, hk => hk
    | .slice _, _, _, _, hk => hk
    | .err t, a, v, _, hk => emitStoreHare_callsOk t a v hk
    | .alias _ t, a, v, _, hk => emitStoreHare_callsOk t a v hk
    | .tuple ts, a, v, _, hk => emitStoreTuple_callsOk 0 ts a v hk
    | .struct _ pk fs, a, v, _, hk => emitStoreStruct_callsOk pk 0 fs a v hk
    | .tagged ms, a, v, _, hk =>
        withJoinUnit_callsOk allowed exits hk (emitStoreTagged_callsOk ms a v trivial)

  private theorem emitStoreTuple_callsOk :
      ∀ (cursor : Nat) (ts : List HareTy) (a : Arg UV qi64)
        (v : Tup (Arg UV) (HareTy.toQbeTysList ts)) {k : QExpr UV UL rs},
        k.callsOk allowed exits → (emitStoreTuple a cursor ts v k).callsOk allowed exits
    | _, [], _, (), _, hk => hk
    | _, hd :: tl, a, _, _, hk =>
        emitAddOff_callsOk allowed exits _ fun ea =>
          emitStoreHare_callsOk hd ea _ (emitStoreTuple_callsOk _ tl a _ hk)

  private theorem emitStoreStruct_callsOk :
      ∀ (packed : Bool) (cursor : Nat) (fs : StructFields) (a : Arg UV qi64)
        (v : Tup (Arg UV) (HareTy.toQbeTysFields fs)) {k : QExpr UV UL rs},
        k.callsOk allowed exits → (emitStoreStruct packed a cursor fs v k).callsOk allowed exits
    | _, _, [], _, (), _, hk => hk
    | packed, _, (_, hd) :: tl, a, _, _, hk =>
        emitAddOff_callsOk allowed exits _ fun ea =>
          emitStoreHare_callsOk hd ea _ (emitStoreStruct_callsOk packed _ tl a _ hk)

  private theorem emitStoreTagged_callsOk :
      ∀ (ms : List HareTy) (a : Arg UV qi64) (v : Tup (Arg UV) (HareTy.toQbeTysTagged ms))
        {k : QExpr UV UL rs},
        k.callsOk allowed exits → (emitStoreTagged a ms v k).callsOk allowed exits
    | [], _, (), _, _ => trivial
    | [t], _, v, _, hk =>
        emitAddOff_callsOk allowed exits _ fun ea => emitStoreHare_callsOk t ea v hk
    | hd :: u :: ms, a, (_, _), _, hk =>
        ⟨emitAddOff_callsOk allowed exits _ fun ea => emitStoreHare_callsOk hd ea _ hk,
          emitStoreTagged_callsOk (u :: ms) a _ hk⟩
end

private theorem unwindT_callsOk :
    ∀ {n : Nat} {ds : List (QExpr UV UL rs → QExpr UV UL rs)},
      (∀ d ∈ ds, DeferCallsOk allowed exits d) →
      ∀ {e : QExpr UV UL rs}, e.callsOk allowed exits →
        (unwindT n ds e).callsOk allowed exits
  | 0, _, _, _, he => he
  | _ + 1, [], _, _, he => he
  | _ + 1, d :: _, hds, _, he =>
      hds d List.mem_cons_self _
        (unwindT_callsOk (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) he)

private theorem unwindIfNeverT_callsOk (r : HareTy)
    {ds : List (QExpr UV UL rs → QExpr UV UL rs)}
    (hds : ∀ d ∈ ds, DeferCallsOk allowed exits d)
    {e : QExpr UV UL rs} (he : e.callsOk allowed exits) :
    (unwindIfNeverT r ds e).callsOk allowed exits := by
  cases r with
  | never => exact unwindT_callsOk allowed exits hds he
  | _ => exact he

/-! ## 2. Expression `callsOk` Theorem (De-Mutualized via `wf_rec_bundle`) -/

private abbrev ExprCallsOkProp {retTy t : HareTy}
    (_Gv : VarCtx (fun _ => Unit) (HVar UV))
    (_Gl : LblCtx (fun _ => Unit) (HLabel UL))
    (Gf : FnCtx HFn HFn)
    (_e₀ : Expr (fun _ => Unit) (fun _ => Unit) HFn retTy t)
    (e₁ : Expr (HVar UV) (HLabel UL) HFn retTy t) : Prop :=
  ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
    {k : HVar UV t → QExpr UV UL rs}
    {retK : HVar UV retTy → QExpr UV UL rs},
    (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
    (∀ d ∈ cds, DeferCallsOk allowed exits d) →
    (∀ v, (k v).callsOk allowed exits) →
    (∀ rv, (retK rv).callsOk allowed exits) →
    (compileExpr cds k retK e₁).callsOk allowed exits

private abbrev ExprListCallsOkProp {retTy : HareTy} {ts : List HareTy}
    (_Gv : VarCtx (fun _ => Unit) (HVar UV))
    (_Gl : LblCtx (fun _ => Unit) (HLabel UL))
    (Gf : FnCtx HFn HFn)
    (_es₀ : ExprList (fun _ => Unit) (fun _ => Unit) HFn retTy ts)
    (es₁ : ExprList (HVar UV) (HLabel UL) HFn retTy ts) : Prop :=
  ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
    {k : Tup (HVar UV) ts → QExpr UV UL rs}
    {retK : HVar UV retTy → QExpr UV UL rs},
    (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
    (∀ d ∈ cds, DeferCallsOk allowed exits d) →
    (∀ vs, (k vs).callsOk allowed exits) →
    (∀ rv, (retK rv).callsOk allowed exits) →
    (compileExprList cds k retK es₁).callsOk allowed exits

private abbrev ExprFieldsCallsOkProp {retTy : HareTy} {fs : StructFields}
    (_Gv : VarCtx (fun _ => Unit) (HVar UV))
    (_Gl : LblCtx (fun _ => Unit) (HLabel UL))
    (Gf : FnCtx HFn HFn)
    (_es₀ : ExprFields (fun _ => Unit) (fun _ => Unit) HFn retTy fs)
    (es₁ : ExprFields (HVar UV) (HLabel UL) HFn retTy fs) : Prop :=
  ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
    {k : Tup (Arg UV) (HareTy.toQbeTysFields fs) → QExpr UV UL rs}
    {retK : HVar UV retTy → QExpr UV UL rs},
    (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
    (∀ d ∈ cds, DeferCallsOk allowed exits d) →
    (∀ vs, (k vs).callsOk allowed exits) →
    (∀ rv, (retK rv).callsOk allowed exits) →
    (compileExprFields cds k retK es₁).callsOk allowed exits

private abbrev MatchArmsCallsOkProp {retTy resTy : HareTy} {ts : List HareTy}
    (_Gv : VarCtx (fun _ => Unit) (HVar UV))
    (_Gl : LblCtx (fun _ => Unit) (HLabel UL))
    (Gf : FnCtx HFn HFn)
    (_as₀ : MatchArms (fun _ => Unit) (fun _ => Unit) HFn retTy resTy ts)
    (as₁ : MatchArms (HVar UV) (HLabel UL) HFn retTy resTy ts) : Prop :=
  ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
    {k : HVar UV resTy → QExpr UV UL rs}
    {retK : HVar UV retTy → QExpr UV UL rs}
    (v : Tup (Arg UV) (HareTy.toQbeTysTagged ts)),
    (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
    (∀ d ∈ cds, DeferCallsOk allowed exits d) →
    (∀ r, (k r).callsOk allowed exits) →
    (∀ rv, (retK rv).callsOk allowed exits) →
    (compileMatchArms cds k retK v as₁).callsOk allowed exits

private abbrev SwitchCasesCallsOkProp {retTy scrutTy resTy : HareTy}
    (_Gv : VarCtx (fun _ => Unit) (HVar UV))
    (_Gl : LblCtx (fun _ => Unit) (HLabel UL))
    (Gf : FnCtx HFn HFn)
    (_cs₀ : SwitchCases (fun _ => Unit) (fun _ => Unit) HFn retTy scrutTy resTy)
    (cs₁ : SwitchCases (HVar UV) (HLabel UL) HFn retTy scrutTy resTy) : Prop :=
  ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
    {k : HVar UV resTy → QExpr UV UL rs}
    {retK : HVar UV retTy → QExpr UV UL rs}
    (v : HVar UV scrutTy),
    (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
    (∀ d ∈ cds, DeferCallsOk allowed exits d) →
    (∀ r, (k r).callsOk allowed exits) →
    (∀ rv, (retK rv).callsOk allowed exits) →
    (compileSwitchCases cds k retK v cs₁).callsOk allowed exits

private theorem compileMatchArmsCons_callsOk {retTy resTy hd : HareTy} {tl : List HareTy}
    {Gf : FnCtx HFn HFn}
    {a₁ : HVar UV hd → Expr (HVar UV) (HLabel UL) HFn retTy resTy}
    {r₁ : MatchArms (HVar UV) (HLabel UL) HFn retTy resTy tl}
    (iha : ∀ (x₁ : HVar UV hd) {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
      {k : HVar UV resTy → QExpr UV UL rs} {retK : HVar UV retTy → QExpr UV UL rs},
      (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
      (∀ d ∈ cds, DeferCallsOk allowed exits d) →
      (∀ v, (k v).callsOk allowed exits) →
      (∀ rv, (retK rv).callsOk allowed exits) →
      (compileExpr cds k retK (a₁ x₁)).callsOk allowed exits)
    (ihr : ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
      {k : HVar UV resTy → QExpr UV UL rs} {retK : HVar UV retTy → QExpr UV UL rs}
      (v : Tup (Arg UV) (HareTy.toQbeTysTagged tl)),
      (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
      (∀ d ∈ cds, DeferCallsOk allowed exits d) →
      (∀ r, (k r).callsOk allowed exits) →
      (∀ rv, (retK rv).callsOk allowed exits) →
      (compileMatchArms cds k retK v r₁).callsOk allowed exits) :
    ∀ {cds : List (QExpr UV UL rs → QExpr UV UL rs)}
      {k : HVar UV resTy → QExpr UV UL rs} {retK : HVar UV retTy → QExpr UV UL rs}
      (v : Tup (Arg UV) (HareTy.toQbeTysTagged (hd :: tl))),
      (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
      (∀ d ∈ cds, DeferCallsOk allowed exits d) →
      (∀ r, (k r).callsOk allowed exits) →
      (∀ rv, (retK rv).callsOk allowed exits) →
      (compileMatchArms cds k retK v (.cons a₁ r₁)).callsOk allowed exits :=
  fun v hGf hcds hk hret => by
    cases tl with
    | nil =>
        cases r₁ with
        | nil => exact iha v hGf hcds hk hret
    | cons _ _ =>
        rcases v with ⟨_, _⟩
        exact ⟨iha _ hGf hcds hk hret, ihr _ hGf hcds hk hret⟩

private theorem compileExpr_callsOk (hex : hareAbortSym ∈ exits)
    {retTy t : HareTy}
    {Gv : VarCtx (fun _ => Unit) (HVar UV)}
    {Gl : LblCtx (fun _ => Unit) (HLabel UL)}
    {Gf : FnCtx HFn HFn}
    {e₀ : Expr (fun _ => Unit) (fun _ => Unit) HFn retTy t}
    {e₁ : Expr (HVar UV) (HLabel UL) HFn retTy t}
    (hwf : Expr.Wf Gv Gl Gf e₀ e₁) :
    @ExprCallsOkProp rs allowed exits retTy t Gv Gl Gf e₀ e₁ :=
  (wf_rec_bundle
    (m1 := @ExprCallsOkProp rs allowed exits)
    (m2 := @ExprListCallsOkProp rs allowed exits)
    (m3 := @ExprFieldsCallsOkProp rs allowed exits)
    (m4 := @MatchArmsCallsOkProp rs allowed exits)
    (m5 := @SwitchCasesCallsOkProp rs allowed exits)
    -- var, const
    (fun _ => fun _ _ hk _ => hk _)
    (fun _ => fun _ _ hk _ => hk _)
    -- unop, binop, cast, isType, isNull
    (fun op ih => fun hGf hcds hk hret =>
      ih hGf hcds (fun x => emitUnOp_callsOk allowed exits op x hk) hret)
    (fun op ih1 ih2 => fun hGf hcds hk hret =>
      ih1 hGf hcds (fun x =>
        ih2 hGf hcds (fun y => emitBinOp_callsOk allowed exits op x y hk) hret) hret)
    (fun op ih => fun hGf hcds hk hret =>
      ih hGf hcds (fun x => emitCastOp_callsOk allowed exits hex op x hk) hret)
    (fun m ih => fun hGf hcds hk hret =>
      ih hGf hcds (fun x => emitIsType_callsOk allowed exits m x (fun b => hk (b, ()))) hret)
    (fun ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    -- mkTuple, projTuple, mkStruct, projStruct
    (fun ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    (fun _ ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    (fun _ _ ih => fun hGf hcds hk hret => ih hGf hcds hk hret)
    (fun _ ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    -- mkSlice, sliceLen, sliceCap, sliceData
    (fun ihd ihl ihc => fun hGf hcds hk hret =>
      ihd hGf hcds (fun _ =>
        ihl hGf hcds (fun _ => ihc hGf hcds (fun _ => hk _) hret) hret) hret)
    (fun ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    (fun ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    (fun ih => fun hGf hcds hk hret => ih hGf hcds (fun _ => hk _) hret)
    -- deref, store
    (fun ih => fun hGf hcds hk hret =>
      ih hGf hcds (fun (a, ()) => emitLoadHare_callsOk allowed exits _ a hk) hret)
    (fun ihp ihv => fun hGf hcds hk hret =>
      ihp hGf hcds (fun (a, ()) =>
        ihv hGf hcds (fun v => emitStoreHare_callsOk allowed exits _ a v (hk ())) hret) hret)
    -- sliceIndex, sliceStore, subslice
    (fun ihs ihi => fun hGf hcds hk hret =>
      ihs hGf hcds (fun _ =>
        ihi hGf hcds (fun _ => ⟨emitLoadHare_callsOk allowed exits _ _ hk, hex⟩) hret) hret)
    (fun ihs ihi ihv => fun hGf hcds hk hret =>
      ihs hGf hcds (fun _ =>
        ihi hGf hcds (fun _ =>
          ⟨ihv hGf hcds (fun v => emitStoreHare_callsOk allowed exits _ _ v (hk ())) hret,
           hex⟩) hret) hret)
    (fun ihs ihlo ihhi => fun hGf hcds hk hret =>
      ihs hGf hcds (fun _ =>
        ihlo hGf hcds (fun _ => ihhi hGf hcds (fun _ => ⟨hk _, hex⟩) hret) hret) hret)
    -- let_, if_, switch_, match_, matchNull
    (fun ihe ihb => fun hGf hcds hk hret =>
      ihe hGf hcds (fun x => ihb () x hGf hcds hk hret) hret)
    (fun ihc iht ihe => fun hGf hcds hk hret =>
      withJoin_callsOk allowed exits hk
        (ihc hGf hcds (fun _ =>
          ⟨iht hGf hcds (fun _ => trivial) hret,
           ihe hGf hcds (fun _ => trivial) hret⟩) hret))
    (fun ihs ihcs => fun hGf hcds hk hret =>
      withJoin_callsOk allowed exits hk
        (ihs hGf hcds (fun v => ihcs v hGf hcds (fun _ => trivial) hret) hret))
    (fun ihs ihas => fun hGf hcds hk hret =>
      withJoin_callsOk allowed exits hk
        (ihs hGf hcds (fun v => ihas v hGf hcds (fun _ => trivial) hret) hret))
    (fun ihs ihn ihp => fun hGf hcds hk hret =>
      withJoin_callsOk allowed exits hk
        (ihs hGf hcds (fun (a, ()) =>
          ⟨ihn hGf hcds (fun _ => trivial) hret,
           ihp () (a, ()) hGf hcds (fun _ => trivial) hret⟩) hret))
    -- block, loop, jump, ret, abort, absurd, defer_, call
    (fun ihb => fun hGf hcds hk hret =>
      ⟨⟨hk _, trivial⟩, ihb () ⟨_, ()⟩ hGf hcds (fun _ => trivial) hret⟩)
    (fun ihi ihb => fun hGf hcds hk hret =>
      ihi hGf hcds (fun _ =>
        ⟨⟨ihb () ⟨_, ()⟩ () ⟨_, ()⟩ () _ hGf hcds (fun _ => trivial) hret,
          hk _, trivial⟩, trivial⟩) hret)
    (fun _ ihe => fun hGf hcds _ hret =>
      ihe hGf hcds (fun _ => unwindT_callsOk allowed exits hcds trivial) hret)
    (fun ihe => fun hGf hcds _ hret =>
      ihe hGf hcds (fun rv => unwindT_callsOk allowed exits hcds (hret rv)) hret)
    (fun _ => fun _ _ _ _ => hex)
    (fun ihe => fun hGf hcds _ hret => ihe hGf hcds (fun _ => trivial) hret)
    (fun _ _ ihc ihb => fun hGf hcds hk hret =>
      let hdok : DeferCallsOk allowed exits (fun next =>
          withJoinUnit next fun jAfter =>
            compileExpr [] (fun _ => jAfter) (fun _ => .hlt) _) :=
        fun _ hnext =>
          withJoinUnit_callsOk allowed exits hnext
            (ihc hGf (fun _ h => nomatch h) (fun _ => trivial) (fun _ => trivial))
      ihb hGf
        (fun d hd => by
          cases hd with
          | head => exact hdok
          | tail _ hd' => exact hcds d hd')
        (fun v => hdok _ (hk v)) hret)
    (fun hm ihes => fun hGf hcds hk hret =>
      ihes hGf hcds
        (fun _ => unwindIfNeverT_callsOk allowed exits _ hcds ⟨hGf _ hm, hk _⟩) hret)
    -- ExprList: nil, cons
    (fun {_ _ _ _} => fun _ _ hk _ => hk ())
    (fun ihh iht => fun hGf hcds hk hret =>
      ihh hGf hcds (fun v => iht hGf hcds (fun vs => hk (v, vs)) hret) hret)
    -- ExprFields: nil, cons
    (fun {_ _ _ _} => fun _ _ hk _ => hk ())
    (fun ihh iht => fun hGf hcds hk hret =>
      ihh hGf hcds (fun v => iht hGf hcds (fun vs => hk (tupAppend v vs)) hret) hret)
    -- MatchArms: nil, cons
    (fun {_ _ _ _ _} => fun _ _ _ _ _ => trivial)
    (fun iha ihr => compileMatchArmsCons_callsOk allowed exits (iha ()) ihr)
    -- SwitchCases: default, case
    (fun ihb => fun _ hGf hcds hk hret => ihb hGf hcds hk hret)
    (fun pat ihb ihr => fun v hGf hcds hk hret =>
      withJoinBool2_callsOk allowed exits
        (ihb hGf hcds hk hret)
        (ihr v hGf hcds hk hret)
        (emitEqBranch_callsOk allowed exits _ v pat trivial trivial))).1 hwf

end CallsOkLemmas

/-! ## 3. Function & Module Acyclicity & Symbol Uniqueness Theorems -/

/-- Every well-formed Hare `Func` has valid calls/exits (`callsOk [] ["hare_abort"]`). -/
theorem Func.toFn_callsOk {as : List HareTy} {r : HareTy} {f : Func as r} (name : Sym)
    (hwf : f.Wf) : (f.toFn name).callsOk [] [hareAbortSym] :=
  compileExpr_callsOk [] [hareAbortSym] List.mem_cons_self
    (hwf (fun _ => Unit) (HVar (fun _ => Unit))
      (fun _ => Unit) (HLabel (fun _ => Unit)) HFn HFn (LeanQbe.T.Tup.units as) _)
    (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ => trivial) (fun _ => trivial)

private theorem allocGroupSyms_nodup_and_disjoint :
    ∀ {sigs : List FnSig} (seen : List Sym) (names : Tup (fun _ : FnSig => String) sigs),
      let res := allocGroupSyms seen names
      (res.2.1.map Prod.fst).Nodup ∧
      (∀ s ∈ res.2.1.map Prod.fst, s ∉ seen) ∧
      (∀ s, s ∈ res.2.2 ↔ s ∈ res.2.1.map Prod.fst ∨ s ∈ seen)
  | [], _, () => ⟨.nil, (fun _ h => nomatch h), fun _ => by dsimp only [allocGroupSyms]; simp⟩
  | (_, _) :: _, seen, (nm, nms) => by
      let sym := freshSym seen nm
      obtain ⟨hnd, hdisj, hseen⟩ := allocGroupSyms_nodup_and_disjoint (sym :: seen) nms
      dsimp only [allocGroupSyms]
      refine ⟨List.nodup_cons.mpr ⟨fun hm => hdisj sym hm List.mem_cons_self, hnd⟩, ?_, ?_⟩
      · intro s hs
        cases hs with
        | head => exact freshSym_not_mem seen nm
        | tail _ hs' => exact fun hm => hdisj s hs' (List.mem_cons_of_mem _ hm)
      · intro s
        rw [hseen s, List.map_cons, List.mem_cons, List.mem_cons]
        constructor
        · rintro (h1 | h2 | h3)
          · exact Or.inl (Or.inr h1)
          · exact Or.inl (Or.inl h2)
          · exact Or.inr h3
        · rintro ((h1 | h2) | h3)
          · exact Or.inr (Or.inl h1)
          · exact Or.inl h2
          · exact Or.inr (Or.inr h3)

private theorem allocGroupSyms_zip_mem :
    ∀ {sigs : List FnSig} (seen : List Sym) (names : Tup (fun _ : FnSig => String) sigs),
      let res := allocGroupSyms seen names
      ∀ p ∈ Tup.zip res.1 res.1, (p.2.2, p.1.1, p.1.2) ∈ res.2.1
  | [], _, (), _, hp => nomatch hp
  | (_, _) :: _, seen, (nm, nms), p, hp => by
      dsimp only [allocGroupSyms] at hp ⊢
      cases hp with
      | head => exact List.mem_cons_self
      | tail _ hp' => exact List.mem_cons_of_mem _ (allocGroupSyms_zip_mem _ nms p hp')

private theorem fnSigs_nodup_and_disjoint {exports : List FnSig} :
    ∀ (seen : List Sym) (m : Module (fun _ => Unit) (fun _ => Unit) HFn exports),
      ((Module.fnSigs seen m).map Prod.fst).Nodup ∧
      ∀ s ∈ (Module.fnSigs seen m).map Prod.fst, s ∉ seen
  | _, .export_ _ => ⟨.nil, fun _ h => nomatch h⟩
  | seen, .letFn name _ rest => by
      let sym := freshSym seen name
      obtain ⟨hnd, hdisj⟩ := fnSigs_nodup_and_disjoint (sym :: seen) (rest sym)
      refine ⟨List.nodup_cons.mpr ⟨fun hm => hdisj sym hm List.mem_cons_self, hnd⟩, ?_⟩
      intro s hs
      cases hs with
      | head => exact freshSym_not_mem seen name
      | tail _ hs' => exact fun hmem => hdisj s hs' (List.mem_cons_of_mem _ hmem)
  | seen, .letMutRec names _ rest => by
      obtain ⟨hndG, hdisjG, hseen'⟩ := allocGroupSyms_nodup_and_disjoint seen names
      obtain ⟨hndR, hdisjR⟩ :=
        fnSigs_nodup_and_disjoint (allocGroupSyms seen names).2.2
          (rest (allocGroupSyms seen names).1)
      dsimp only [Module.fnSigs]
      rw [List.map_append]
      refine ⟨List.nodup_append.mpr ⟨hndG, hndR, ?_⟩, ?_⟩
      · intro a ha b hb hab
        exact hdisjR b hb ((hseen' b).mpr (Or.inl (hab ▸ ha)))
      · intro s hs hmem
        rcases List.mem_append.mp hs with h1 | h2
        · exact hdisjG s h1 hmem
        · exact hdisjR s h2 ((hseen' s).mpr (Or.inr hmem))

/-- Unconditional symbol uniqueness for every compiled `ClosedModule.toT`. -/
theorem ClosedModule.toT_namesNodup {exports : List FnSig} (M : ClosedModule exports) :
    M.toT.namesNodup := by
  have ⟨hnd, _⟩ := fnSigs_nodup_and_disjoint [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)
  unfold LeanQbe.T.Module.namesNodup LeanQbe.T.Module.names ClosedModule.toT
  simp only [List.map_nil, List.append_nil, List.map_map, Function.comp_def]
  have hmap :
      ((Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)).zipIdx.map
        (fun x => x.1.1)) =
      (Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)).map Prod.fst := by
    generalize Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn) = l
    clear hnd
    have go : ∀ (k : Nat) (xs : List (Sym × List HareTy × HareTy)),
        (xs.zipIdx k).map (fun x => x.1.1) = xs.map Prod.fst := by
      intro k xs
      induction xs generalizing k with
      | nil => rfl
      | cons hd tl ih => exact congrArg (hd.1 :: ·) (ih (k + 1))
    exact go 0 l
  simpa [hmap] using hnd

private theorem module_fnBody_callsOk {exports : List FnSig} :
    ∀ {Gf : FnCtx HFn HFn}
      {m₀ : Module (fun _ => Unit) (fun _ => Unit) HFn exports}
      {m₁ : Module (HVar (fun _ => Unit)) (HLabel (fun _ => Unit)) HFn exports},
      Module.Wf Gf m₀ m₁ →
      m₀.IsAcyclic →
      ∀ (allowed : List SigEntry) (seen : List Sym) (j : Nat),
        (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
        ∀ (k : Nat) (sym : Sym) (as : List HareTy) (r : HareTy),
          (Module.fnSigs seen m₀)[k]? = some (sym, as, r) →
          (Module.fnBody (V := fun _ => Unit) (L := fun _ => Unit)
            as r (LeanQbe.T.Tup.units _) (j + k) j seen m₁).callsOk
            (((Module.fnSigs seen m₀).take k).map
              (fun p => (p.1, HareTy.toQbeTysList p.2.1, p.2.2.toQbeTys)) ++ allowed)
            [hareAbortSym]
  | _, _, _, .export_ _, _, _, _, _, _, _, _, _, _, hget => by cases hget
  | _, _, _, .letMutRec _ _ _, hacyc, _, _, _, _, _, _, _, _, _ => False.elim hacyc
  | _, _, _, .letFn (as := as0) (r := r0) name hb hk, hacyc,
      allowed, seen, j, hGf, k, sym, as, r, hget => by
      cases k with
      | zero =>
          dsimp only [Module.fnSigs] at hget
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl, rfl⟩
          rw [Nat.add_zero]
          dsimp only [Module.fnSigs, Module.fnBody, List.take, List.map, List.nil_append]
          simp only [↓reduceIte, and_self, ↓reduceDIte]
          exact compileExpr_callsOk allowed [hareAbortSym] List.mem_cons_self
            (hb (LeanQbe.T.Tup.units _) _) hGf (fun _ h => nomatch h)
            (fun _ => trivial) (fun _ => trivial)
      | succ k =>
          dsimp only [Module.fnSigs] at hget
          simp only [List.getElem?_cons_succ] at hget
          let sym0 := freshSym seen name
          have hne : j ≠ j + 1 + k := by omega
          have hadd : j + (k + 1) = j + 1 + k := by omega
          dsimp only [Module.fnBody]
          simp only [hadd, hne, ↓reduceIte]
          let sig0 : SigEntry := (sym0, HareTy.toQbeTysList as0, r0.toQbeTys)
          have ih := module_fnBody_callsOk (hk sym0 sym0) (hacyc sym0) (sig0 :: allowed)
            (sym0 :: seen) (j + 1)
            (fun p hp => by
              cases hp with
              | head => exact List.mem_cons_self
              | tail _ hp' => exact List.mem_cons_of_mem _ (hGf p hp'))
            k sym as r hget
          refine expr_callsOk_mono (fun s hs => ?_) _ ih
          dsimp only [Module.fnSigs]
          simp only [List.take_succ_cons, List.map_cons, List.cons_append]
          rcases List.mem_append.mp hs with h1 | h2
          · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | h2'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2')

/-- Every compiled function in an acyclic `M.toT` only calls earlier module functions and exits
only to `"hare_abort"`. -/
theorem ClosedModule.toT_callsOk {exports : List FnSig} {M : ClosedModule exports} (hwf : M.Wf)
    (hacyc : (M (fun _ => Unit) (fun _ => Unit) HFn).IsAcyclic) :
    ∀ pre fn post, M.toT.fns = pre ++ fn :: post →
      fn.callsOk (pre.map Fn.sig ++ M.toT.externs.map LeanQbe.T.Extern.sig) M.toT.exits := by
  intro pre fn post hsplit
  let sigs := Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)
  let k := pre.length
  have hgetFn : M.toT.fns[k]? = some fn := by
    rw [hsplit]
    simp [k]
  simp only [ClosedModule.toT, List.getElem?_map, List.getElem?_zipIdx] at hgetFn
  cases hs : sigs[k]? with
  | none =>
      change (Option.map _ (Option.map _ sigs[k]?)) = some fn at hgetFn
      rw [hs] at hgetFn
      cases hgetFn
  | some entry =>
      rcases entry with ⟨sym, as, r⟩
      change (Option.map _ (Option.map _ sigs[k]?)) = some fn at hgetFn
      rw [hs] at hgetFn
      simp only [Option.map_some, Option.some.injEq, Nat.zero_add] at hgetFn
      subst hgetFn
      have hpre : pre.map Fn.sig =
          (sigs.take k).map (fun p => (p.1, HareTy.toQbeTysList p.2.1, p.2.2.toQbeTys)) := by
        have htake : M.toT.fns.take k = pre := by
          rw [hsplit]
          simp [k]
        rw [← htake]
        simp only [ClosedModule.toT, ← List.map_take, List.map_map, Function.comp_def, Fn.sig]
        have go : ∀ (n start : Nat) (xs : List (Sym × List HareTy × HareTy)),
            ((xs.zipIdx start).take n).map
              (fun x => (x.1.1, HareTy.toQbeTysList x.1.2.1, x.1.2.2.toQbeTys)) =
            (xs.take n).map (fun p => (p.1, HareTy.toQbeTysList p.2.1, p.2.2.toQbeTys)) := by
          intro n
          induction n with
          | zero => intro _ _; rfl
          | succ n ih =>
              intro start xs
              cases xs with
              | nil => rfl
              | cons hd tl => exact congrArg (_ :: ·) (ih (start + 1) tl)
        exact go k 0 sigs
      have hok := module_fnBody_callsOk
        (hwf (fun _ => Unit) (HVar (fun _ => Unit))
          (fun _ => Unit) (HLabel (fun _ => Unit)) HFn HFn) hacyc
        [] [hareAbortSym] 0 (fun _ hp => nomatch hp) k sym as r hs
      simpa only [ClosedModule.toT, List.map_nil, List.append_nil, hpre, Nat.zero_add,
        Fn.callsOk] using hok

/-! ## 4. Unconditional Cyclic Call & Exit Closure (`ClosedModule.toT_callsOkRec`) -/

private theorem fnBodies_fnBody_callsOk (allowed : List SigEntry) :
    ∀ {sigs : List FnSig} {Gf : FnCtx HFn HFn}
      {bs₀ : FnBodies (fun _ => Unit) (fun _ => Unit) HFn sigs}
      {bs₁ : FnBodies (HVar UV) (HLabel UL) HFn sigs},
      FnBodies.Wf Gf bs₀ bs₁ →
      (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allowed) →
      ∀ (as : List HareTy) (r : HareTy) (idx : Nat),
        (FnBodies.fnBody (V := UV) (L := UL) as r (LeanQbe.T.Tup.units _) idx bs₁).callsOk
          allowed [hareAbortSym]
  | [], _, _, _, .nil, _, _, _, _ => trivial
  | (_, _) :: _, _, _, _, .cons (as := as') (r := r') hb _, hGf, as, r, 0 => by
      dsimp only [FnBodies.fnBody]
      by_cases h : as' = as ∧ r' = r
      · rw [dite_eq_left h]
        rcases h with ⟨rfl, rfl⟩
        exact compileExpr_callsOk allowed [hareAbortSym] List.mem_cons_self
          (hb (LeanQbe.T.Tup.units _) _) hGf (fun _ hp => nomatch hp)
          (fun _ => trivial) (fun _ => trivial)
      · rw [dite_eq_right h]; trivial
  | (_, _) :: _, _, _, _, .cons _ hrest, hGf, as, r, idx + 1 =>
      fnBodies_fnBody_callsOk allowed hrest hGf as r idx

private theorem module_fnBody_callsOkRec {exports : List FnSig} (allSigs : List SigEntry) :
    ∀ {Gf : FnCtx HFn HFn}
      {m₀ : Module (fun _ => Unit) (fun _ => Unit) HFn exports}
      {m₁ : Module (HVar UV) (HLabel UL) HFn exports},
      Module.Wf Gf m₀ m₁ →
      ∀ (seen : List Sym) (j : Nat),
        (∀ p ∈ Gf, (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allSigs) →
        (∀ e ∈ Module.fnSigs seen m₀,
          (e.1, HareTy.toQbeTysList e.2.1, e.2.2.toQbeTys) ∈ allSigs) →
        ∀ (as : List HareTy) (r : HareTy) (i : Nat),
          (Module.fnBody (V := UV) (L := UL) as r (LeanQbe.T.Tup.units _) i j seen m₁).callsOk
            allSigs [hareAbortSym]
  | _, _, _, .export_ _, _, _, _, _, _, _, _ => trivial
  | _, _, _, .letFn (as := as') (r := r') name hb hk, seen, j, hGf, hsub, as, r, i => by
      dsimp only [Module.fnBody]
      by_cases hji : j = i
      · rw [ite_eq_left hji]
        by_cases h : as' = as ∧ r' = r
        · rw [dite_eq_left h]
          rcases h with ⟨rfl, rfl⟩
          exact compileExpr_callsOk allSigs [hareAbortSym] List.mem_cons_self
            (hb (LeanQbe.T.Tup.units _) _) hGf (fun _ hp => nomatch hp)
            (fun _ => trivial) (fun _ => trivial)
        · rw [dite_eq_right h]; trivial
      · rw [ite_eq_right hji]
        let sym := freshSym seen name
        refine module_fnBody_callsOkRec allSigs (hk sym sym) (sym :: seen) (j + 1) ?_ ?_ as r i
        · intro p hp
          cases hp with
          | head =>
              exact hsub (sym, _, _) (by dsimp only [Module.fnSigs]; exact List.mem_cons_self)
          | tail _ hp' => exact hGf p hp'
        · intro e he
          exact hsub e (by dsimp only [Module.fnSigs]; exact List.mem_cons_of_mem _ he)
  | _, _, _, .letMutRec (sigs := sigs) names hbs hk, seen, j, hGf, hsub, as, r, i => by
      dsimp only [Module.fnBody]
      let res := allocGroupSyms seen names
      have hGf' : ∀ p ∈ (Tup.zip res.1 res.1 ++ _),
          (p.2.2, HareTy.toQbeTysList p.1.1, p.1.2.toQbeTys) ∈ allSigs := fun p hp => by
        rcases List.mem_append.mp hp with h1 | h2
        · have hmem := allocGroupSyms_zip_mem seen names p h1
          exact hsub _ (by dsimp only [Module.fnSigs]; exact List.mem_append_left _ hmem)
        · exact hGf p h2
      by_cases hrange : j ≤ i ∧ i < j + sigs.length
      · rw [ite_eq_left hrange]
        exact fnBodies_fnBody_callsOk allSigs (hbs res.1 res.1) hGf' as r _
      · rw [ite_eq_right hrange]
        refine module_fnBody_callsOkRec allSigs (hk res.1 res.1) res.2.2 _ hGf' ?_ as r i
        intro e he
        exact hsub e (by dsimp only [Module.fnSigs]; exact List.mem_append_right _ he)

/-- Unconditional cyclic well-formedness & call/exit closure for every well-formed Hare module
(`letFn` and `letMutRec` alike). -/
theorem ClosedModule.toT_callsOkRec {exports : List FnSig} {M : ClosedModule exports}
    (hwf : M.Wf) :
    LeanQbe.T.LinkRec.CallsOkRec M.toT := by
  refine ⟨M.toT_namesNodup, fun fn hfn => ⟨M.toT_fns_wf hwf fn hfn, ?_⟩⟩
  have hsub : ∀ e ∈ Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn),
      (e.1, HareTy.toQbeTysList e.2.1, e.2.2.toQbeTys) ∈ M.toT.sigs := by
    intro e he
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp he
    have hmemZip : (e, i) ∈
        (Module.fnSigs [hareAbortSym] (M (fun _ => Unit) (fun _ => Unit) HFn)).zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simpa using hget)
    have hmemFn :
        (⟨e.1, HareTy.toQbeTysList e.2.1, e.2.2.toQbeTys,
          fun V L xs => Module.fnBody e.2.1 e.2.2 xs i 0 [hareAbortSym]
            (M (HVar V) (HLabel L) HFn)⟩ : Fn) ∈ M.toT.fns :=
      List.mem_map.mpr ⟨(e, i), hmemZip, rfl⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hmemFn, rfl⟩)
  simp only [ClosedModule.toT, List.mem_map] at hfn
  obtain ⟨⟨⟨sym, as, r⟩, i⟩, _, rfl⟩ := hfn
  exact module_fnBody_callsOkRec M.toT.sigs
    (hwf (fun _ => Unit) (HVar UV) (fun _ => Unit) (HLabel UL) HFn HFn)
    [hareAbortSym] 0 (fun _ hp => nomatch hp) hsub as r i

end

end LeanQbe.T.Frontend.Hare
