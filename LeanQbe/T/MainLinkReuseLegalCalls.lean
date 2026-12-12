module

public import LeanQbe.T.Legal
public import LeanQbe.T.Module
import LeanQbe.T.WfLemmas

/-!
# Target Legalization `callsOk` Preservation (`MainLinkReuseLegalCalls`)

Proves that `Func.legal` preserves `Expr.callsOk`, mapping each callee signature
`(g, as, bs)` to `(g, target.legalSig as, target.legalSig bs)` while preserving `exits`:

* `legalOp_callsOk`, `legalLoad_callsOk`, `legalStore_callsOk`
* `legalExpr_callsOk`, `Func.legal_callsOk`
-/

set_option autoImplicit false

namespace LeanQbe.T

/-- Map a pre-legal `SigEntry` through `target.legalSig`. -/
@[expose] public def sigEntryLegal (target : LegalTarget) (e : SigEntry) : SigEntry :=
  (e.1, target.legalSig e.2.1, target.legalSig e.2.2)

section LegalCallsHelpers

private abbrev UArg := Arg (fun _ => Unit)
private abbrev UExpr := Expr (fun _ => Unit) (fun _ => Unit)

private theorem callsOk_ite {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {c : Prop} [Decidable c] {t e : UExpr rs}
    (ht : c → t.callsOk allowed exits) (hf : ¬c → e.callsOk allowed exits) :
    (if c then t else e).callsOk allowed exits := by
  by_cases h : c <;> simp [h, ht, hf]

private theorem callsOk_dite {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {c : Prop} [Decidable c] {t : c → UExpr rs} {e : ¬c → UExpr rs}
    (ht : ∀ h, (t h).callsOk allowed exits) (hf : ∀ h, (e h).callsOk allowed exits) :
    (dite c t e).callsOk allowed exits := by
  by_cases h : c <;> simp [h, ht, hf]

private theorem callsOk_let {allowed : List SigEntry} {exits : List Sym} {rs ts : List Ty}
    {op : Op (fun _ => Unit) ts} {k : Tup (fun _ => Unit) ts → UExpr rs}
    (h : ∀ xs, (k xs).callsOk allowed exits) :
    (Expr.let_ op k).callsOk allowed exits := h _

local macro "solve_calls_cps" h:ident : tactic =>
  `(tactic| (
    try dsimp only [Expr.callsOk] at *;
    repeat' (first
      | exact trivial
      | assumption
      | exact $h _
      | exact $h _ _
      | exact $h _ _ _
      | exact $h _ _ _ _
      | exact $h _ _ _ _ _ _ _ _
      | (dsimp only [Expr.callsOk]; try intro _)
      | (refine callsOk_ite (fun _ => ?_) (fun _ => ?_))
      | (refine callsOk_dite (fun _ => ?_) (fun _ => ?_)))))

section BaseCalls

variable {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}

private theorem emitSextToW_callsOk {n w : Nat} {x : UArg (.bits w)}
    {k : UArg (.bits w) → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitSextToW n w x k).callsOk allowed exits := by
  unfold emitSextToW; solve_calls_cps hk

private theorem emitMaskToN_callsOk {n w : Nat} {x : UArg (.bits w)}
    {k : UArg (.bits w) → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitMaskToN n w x k).callsOk allowed exits := by
  unfold emitMaskToN; solve_calls_cps hk

private theorem emitCountModMul_callsOk {w n : Nat} {x : UArg (.bits w)}
    {k : UArg (.bits w) → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitCountModMul w n x k).callsOk allowed exits := by
  unfold emitCountModMul; solve_calls_cps hk

private theorem emitCountMod_callsOk {n w : Nat} {c : UArg (.bits w)}
    {k : UArg (.bits w) → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitCountMod n w c k).callsOk allowed exits := by
  unfold emitCountMod
  cases c with
  | imm _ => exact hk _
  | var _ =>
    repeat (first
      | exact hk _
      | exact emitCountModMul_callsOk (fun _ => hk _)
      | exact emitCountModMul_callsOk hk
      | dsimp only [Expr.callsOk]
      | split)

private theorem emitBoolCmp_callsOk {o : CmpOp} {a b : UArg .bool}
    {k : UArg .bool → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitBoolCmp o a b k).callsOk allowed exits := by
  cases o <;> dsimp only [emitBoolCmp, Expr.callsOk] <;> exact hk _

private theorem emitBoolSelect_callsOk {c a b : UArg .bool}
    {k : UArg .bool → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitBoolSelect c a b k).callsOk allowed exits := by
  unfold emitBoolSelect; solve_calls_cps hk

private theorem pushLeafWord64_callsOk {w : Nat} {leaf : UArg i64}
    {ws : List (UArg i64)} {acc : UArg i64} {accBits : Nat}
    {k : List (UArg i64) → UArg i64 → Nat → UExpr rs}
    (hk : ∀ ws' acc' bits', (k ws' acc' bits').callsOk allowed exits) :
    (pushLeafWord64 w leaf ws acc accBits k).callsOk allowed exits := by
  unfold pushLeafWord64; solve_calls_cps hk

private theorem words2ToDwords4_callsOk {w0 w1 : UArg i64}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ d0 d1 d2 d3, (k d0 d1 d2 d3).callsOk allowed exits) :
    (words2ToDwords4 w0 w1 k).callsOk allowed exits := by
  unfold words2ToDwords4; solve_calls_cps hk

private theorem dwords4ToWords2_callsOk {d0 d1 d2 d3 : UArg i32}
    {k : UArg i64 → UArg i64 → UExpr rs}
    (hk : ∀ w0 w1, (k w0 w1).callsOk allowed exits) :
    (dwords4ToWords2 d0 d1 d2 d3 k).callsOk allowed exits := by
  unfold dwords4ToWords2; solve_calls_cps hk

private theorem dwordToBytes4_callsOk {d : UArg i32}
    {k : UArg i8 → UArg i8 → UArg i8 → UArg i8 → UExpr rs}
    (hk : ∀ b0 b1 b2 b3, (k b0 b1 b2 b3).callsOk allowed exits) :
    (dwordToBytes4 d k).callsOk allowed exits := by
  unfold dwordToBytes4; solve_calls_cps hk

private theorem bytes4ToDword_callsOk {b0 b1 b2 b3 : UArg i8}
    {k : UArg i32 → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (bytes4ToDword b0 b1 b2 b3 k).callsOk allowed exits := by
  unfold bytes4ToDword; solve_calls_cps hk

private theorem scalarBlendwLane_callsOk {imm : BitVec 8} {idx : Nat} {ai bi : UArg i32}
    {k : UArg i32 → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (scalarBlendwLane imm idx ai bi k).callsOk allowed exits := by
  dsimp only [scalarBlendwLane]
  cases imm.getLsbD (2 * idx) <;> cases imm.getLsbD (2 * idx + 1) <;> solve_calls_cps hk

private theorem emitShaMix3_callsOk {thirdLshr : Bool} {n1 n2 n3 : Nat} {x : UArg i32}
    {k : UArg i32 → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitShaMix3 thirdLshr n1 n2 n3 x k).callsOk allowed exits := by
  cases thirdLshr <;> dsimp only [emitShaMix3, emitRotr32, emitLshr32, emitXor32] <;>
    solve_calls_cps hk

private theorem emitShaCh_callsOk {x y z : UArg i32}
    {k : UArg i32 → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitShaCh x y z k).callsOk allowed exits := by
  unfold emitShaCh emitAnd32 emitNot32 emitXor32; solve_calls_cps hk

private theorem emitShaMaj_callsOk {x y z : UArg i32}
    {k : UArg i32 → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitShaMaj x y z k).callsOk allowed exits := by
  unfold emitShaMaj emitAnd32 emitXor32; solve_calls_cps hk

end BaseCalls

local macro "solve_legal_cps" h:ident : tactic =>
  `(tactic| (
    try dsimp only [Expr.callsOk] at *;
    repeat' (first
      | exact trivial
      | assumption
      | exact $h _
      | exact $h _ _
      | exact $h _ _ _
      | exact $h _ _ _ _
      | exact $h _ _ _ _ _ _ _ _
      | (dsimp only [Expr.callsOk]; try intro _)
      | (refine emitSextToW_callsOk fun _ => ?_)
      | (refine emitMaskToN_callsOk fun _ => ?_)
      | (refine emitCountMod_callsOk fun _ => ?_)
      | (refine emitBoolCmp_callsOk fun _ => ?_)
      | (refine emitBoolSelect_callsOk fun _ => ?_)
      | (refine pushLeafWord64_callsOk fun _ _ _ => ?_)
      | (refine dwordToBytes4_callsOk fun _ _ _ _ => ?_)
      | (refine bytes4ToDword_callsOk fun _ => ?_)
      | (refine scalarBlendwLane_callsOk fun _ => ?_)
      | (refine emitShaMix3_callsOk fun _ => ?_)
      | (refine emitShaCh_callsOk fun _ => ?_)
      | (refine emitShaMaj_callsOk fun _ => ?_)
      | (refine callsOk_ite (fun _ => ?_) (fun _ => ?_))
      | (refine callsOk_dite (fun _ => ?_) (fun _ => ?_)))))

local macro "solve_op_cps" h:ident : tactic =>
  `(tactic| (
    try dsimp only [Expr.callsOk] at *;
    repeat' (first
      | exact trivial
      | assumption
      | exact $h _
      | (dsimp only [Expr.callsOk]; try intro _)
      | (refine emitSextToW_callsOk fun _ => ?_)
      | (refine emitMaskToN_callsOk fun _ => ?_)
      | (refine emitCountMod_callsOk fun _ => ?_)
      | (refine emitBoolCmp_callsOk fun _ => ?_)
      | (refine emitBoolSelect_callsOk fun _ => ?_)
      | (refine callsOk_ite (fun _ => ?_) (fun _ => ?_))
      | (refine callsOk_dite (fun _ => ?_) (fun _ => ?_)))))

section BaseCallsMore

variable {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}

private theorem extractBitsFromWords64_callsOk
    {words : List (UArg i64)} {off w : Nat}
    {k : UArg i64 → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (extractBitsFromWords64 words off w k).callsOk allowed exits := by
  unfold extractBitsFromWords64; solve_legal_cps hk

private theorem emitTernlog_go_step {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (t : Ty) (zeroVal : Val t) (imm : BitVec 8) (k : Arg V t → Expr V L rs)
    (idx : Nat) (acc : Option (Arg V t)) (a b c na nb nc : Arg V t) :
    emitTernlog.go t zeroVal imm k idx acc a b c na nb nc =
      if _ : idx ≥ 8 then
        match acc with | some res => k res | none => k (.imm zeroVal)
      else if _ : imm.getLsbD idx then
        let pa := if _ : idx / 4 % 2 == 1 then a else na
        let pb := if _ : idx / 2 % 2 == 1 then b else nb
        let pc := if _ : idx % 2 == 1 then c else nc
        .let_ (op2 (.and t) pa pb) fun (t1, ()) =>
        .let_ (op2 (.and t) (.var t1) pc) fun (term, ()) =>
        match acc with
        | none => emitTernlog.go t zeroVal imm k (idx + 1) (some (.var term)) a b c na nb nc
        | some prev =>
          .let_ (op2 (.or t) prev (.var term)) fun (acc', ()) =>
          emitTernlog.go t zeroVal imm k (idx + 1) (some (.var acc')) a b c na nb nc
      else emitTernlog.go t zeroVal imm k (idx + 1) acc a b c na nb nc := by
  delta emitTernlog.go emitTernlog.go._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem emitTernlog_go_callsOk (t : Ty) (zeroVal : Val t) (imm : BitVec 8)
    (k : UArg t → UExpr rs) (hk : ∀ r, (k r).callsOk allowed exits)
    (a b c na nb nc : UArg t) :
    ∀ (d idx : Nat), 8 - idx ≤ d → ∀ acc,
      (emitTernlog.go t zeroVal imm k idx acc a b c na nb nc).callsOk allowed exits
  | 0, idx, hd, _ => by
    have hge : idx ≥ 8 := by omega
    rw [emitTernlog_go_step]; simp only [hge, ↓reduceDIte]; split <;> exact hk _
  | d + 1, idx, hd, acc => by
    rw [emitTernlog_go_step]
    by_cases hge : idx ≥ 8
    · simp only [hge, ↓reduceDIte]; split <;> exact hk _
    · simp only [hge, ↓reduceDIte]
      split
      · dsimp only [Expr.callsOk]
        cases acc <;> exact emitTernlog_go_callsOk t zeroVal imm k hk a b c na nb nc d (idx + 1)
          (by omega) _
      · exact emitTernlog_go_callsOk t zeroVal imm k hk a b c na nb nc d (idx + 1) (by omega) _

private theorem emitTernlog_callsOk {t : Ty} {zeroVal onesVal : Val t} {a b c : UArg t}
    {imm : BitVec 8} {k : UArg t → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitTernlog t zeroVal onesVal a b c imm k).callsOk allowed exits := by
  unfold emitTernlog; split; · exact hk _
  · split; · exact hk _
    · dsimp only [Expr.callsOk]
      exact emitTernlog_go_callsOk t zeroVal imm k hk a b c _ _ _ 8 0 (Nat.le_refl _) none

private theorem emitTernlogBits_callsOk {w : Nat} {a b c : UArg (.bits w)} {imm : BitVec 8}
    {k : UArg (.bits w) → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitTernlogBits w a b c imm k).callsOk allowed exits := emitTernlog_callsOk hk

private theorem emitTernlogBool_callsOk {a b c : UArg .bool} {imm : BitVec 8}
    {k : UArg .bool → UExpr rs} (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitTernlogBool a b c imm k).callsOk allowed exits := emitTernlog_callsOk hk

private theorem unpackToLeaves_callsOk (target : LegalTarget) :
    ∀ (t : Ty) (x : UArg t) (k : Tup UArg (target.leafTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) → (unpackToLeaves target t x k).callsOk allowed exits
  | .bool, _, _, hk | .float _, _, _, hk => hk _
  | .bits _, _, k, hk => by dsimp only [unpackToLeaves]; solve_calls_cps hk
  | .pair a b, p, k, hk => by
    dsimp only [unpackToLeaves]
    cases p with
    | imm _ => exact hk _
    | var _ =>
      dsimp only [Expr.callsOk]
      exact unpackToLeaves_callsOk target a _ _ fun _ =>
        unpackToLeaves_callsOk target b _ _ fun _ => hk _

private theorem unpackToLegal_callsOk (target : LegalTarget) :
    ∀ (t : Ty) (x : UArg t) (k : Tup UArg (target.legalTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) → (unpackToLegal target t x k).callsOk allowed exits
  | .bool, _, _, hk | .float _, _, _, hk => hk _
  | .bits _, _, k, hk => by dsimp only [unpackToLegal]; solve_calls_cps hk
  | .pair a b, p, k, hk => by
    dsimp only [unpackToLegal]; split; · exact hk _
    · cases p with
      | imm _ => exact hk _
      | var _ =>
        dsimp only [Expr.callsOk]
        exact unpackToLegal_callsOk target a _ _ fun _ =>
          unpackToLegal_callsOk target b _ _ fun _ => hk _

private theorem packFromLegal_callsOk (target : LegalTarget) :
    ∀ (t : Ty) (xs : Tup UArg (target.legalTys t)) (k : UArg t → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) → (packFromLegal target t xs k).callsOk allowed exits
  | .bool, (_, ()), _, hk | .float _, (_, ()), _, hk => hk _
  | .bits _, (_, ()), _, hk => by dsimp only [packFromLegal]; solve_calls_cps hk
  | .pair a b, _, _, hk => by
    dsimp only [packFromLegal]; split; · exact hk _
    · exact packFromLegal_callsOk target a _ _ fun _ =>
        packFromLegal_callsOk target b _ _ fun _ => hk _

private theorem splitLegalToLeaves_callsOk (target : LegalTarget) :
    ∀ (t : Ty) (xs : Tup UArg (target.legalTys t))
      (k : Tup UArg (target.leafTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (splitLegalToLeaves target t xs k).callsOk allowed exits
  | .bool, _, _, hk | .bits _, _, _, hk | .float _, _, _, hk => hk _
  | .pair a b, xs, k, hk => by
    dsimp only [splitLegalToLeaves]; split
    · exact unpackToLeaves_callsOk target (.pair a b) _ k hk
    · exact splitLegalToLeaves_callsOk target a _ _ fun _ =>
        splitLegalToLeaves_callsOk target b _ _ fun _ => hk _

private theorem packLeavesToLegal_callsOk (target : LegalTarget) :
    ∀ (t : Ty) (xs : Tup UArg (target.leafTys t))
      (k : Tup UArg (target.legalTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (packLeavesToLegal target t xs k).callsOk allowed exits
  | .bool, _, _, hk | .bits _, _, _, hk | .float _, _, _, hk => hk _
  | .pair a b, _, k, hk => by
    dsimp only [packLeavesToLegal]; split
    · exact packLeavesToLegal_callsOk target a _ _ fun _ =>
        packLeavesToLegal_callsOk target b _ _ fun _ =>
          packFromLegal_callsOk target a _ _ fun _ =>
            packFromLegal_callsOk target b _ _ fun _ => hk _
    · exact packLeavesToLegal_callsOk target a _ _ fun _ =>
        packLeavesToLegal_callsOk target b _ _ fun _ => hk _

private theorem combineLegalPair_callsOk (target : LegalTarget) (a b : Ty)
    (la : Tup UArg (target.legalTys a)) (lb : Tup UArg (target.legalTys b))
    (k : Tup UArg (target.legalTys (.pair a b)) → UExpr rs)
    (hk : ∀ res, (k res).callsOk allowed exits) :
    (combineLegalPair target a b la lb k).callsOk allowed exits := by
  dsimp only [combineLegalPair]; split
  · exact splitLegalToLeaves_callsOk target a _ _ fun _ =>
      splitLegalToLeaves_callsOk target b _ _ fun _ =>
        packLeavesToLegal_callsOk target (.pair a b) _ _ hk
  · exact hk _

private theorem splitLegalPair_callsOk (target : LegalTarget) (a b : Ty)
    (lp : Tup UArg (target.legalTys (.pair a b)))
    (k : Tup UArg (target.legalTys a) → Tup UArg (target.legalTys b) → UExpr rs)
    (hk : ∀ la lb, (k la lb).callsOk allowed exits) :
    (splitLegalPair target a b lp k).callsOk allowed exits := by
  dsimp only [splitLegalPair]; split
  · exact splitLegalToLeaves_callsOk target (.pair a b) _ _ fun _ =>
      packLeavesToLegal_callsOk target a _ _ fun _ =>
        packLeavesToLegal_callsOk target b _ _ fun _ => hk _ _
  · exact hk _ _

private theorem legalCollectMsbs_callsOk (target : LegalTarget)
    (h64 : target.widenWidth 64 = 64) :
    ∀ (u : Ty) (xs : Tup UArg (target.legalTys u))
      (cont : UArg (.bits (target.widenWidth 64)) → UExpr rs),
      (∀ res, (cont res).callsOk allowed exits) →
      (legalCollectMsbs target h64 u xs cont).callsOk allowed exits
  | .bool, _, _, hk | .float _, _, _, hk => hk _
  | .bits _, (_, ()), _, hk => by
    dsimp only [legalCollectMsbs]; split
    · exact hk _
    · dsimp only [Expr.callsOk]; split
      · exact hk _
      · split
        · dsimp only [Expr.callsOk]; exact hk _
        · exact hk _
  | .pair u1 u2, xs, cont, hk => by
    dsimp only [legalCollectMsbs]; split
    · split
      · dsimp only [Expr.callsOk]; exact hk _
      · exact splitLegalPair_callsOk target u1 u2 xs _ fun _ _ =>
          legalCollectMsbs_callsOk target h64 u1 _ _ fun _ =>
            legalCollectMsbs_callsOk target h64 u2 _ _ fun _ => hk _
    · exact legalCollectMsbs_callsOk target h64 u1 _ _ fun _ =>
        legalCollectMsbs_callsOk target h64 u2 _ _ fun _ => hk _

private theorem legalSplat_callsOk (target : LegalTarget) (s : Ty)
    (xs : Tup UArg (target.legalTys s)) :
    ∀ (v : Ty) (k : Tup UArg (target.legalTys v) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalSplat target s xs v k).callsOk allowed exits
  | .bool, _, hk | .bits _, _, hk | .float _, _, hk => by
    dsimp only [legalSplat]; split <;> exact hk _
  | .pair a b, k, hk => by
    dsimp only [legalSplat]; split
    · exact hk _
    · split
      · exact hk _
      · have hrec : (legalSplat target s xs a fun ra =>
            legalSplat target s xs b fun rb =>
            combineLegalPair target a b ra rb k).callsOk allowed exits :=
          legalSplat_callsOk target s xs a _ fun _ =>
            legalSplat_callsOk target s xs b _ fun _ =>
              combineLegalPair_callsOk target a b _ _ k hk
        split
        · split
          · split
            · dsimp only [Expr.callsOk]; exact hk _
            · exact hrec
          · exact hrec
        · exact hrec

private theorem legalExtractLane_callsOk (target : LegalTarget) (e : Ty) :
    ∀ (v : Ty) (i : Nat) (xs : Tup UArg (target.legalTys v))
      (k : Tup UArg (target.legalTys e) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalExtractLane target e v i xs k).callsOk allowed exits
  | .bool, _, _, _, hk | .bits _, _, _, _, hk | .float _, _, _, _, hk => by
    dsimp only [legalExtractLane]; split
    · split <;> exact hk _
    · exact hk _
  | .pair a b, i, xs, k, hk => by
    dsimp only [legalExtractLane]; split
    · split <;> exact hk _
    · split
      · split
        · split
          · split
            · split
              · dsimp only [Expr.callsOk]; exact hk _
              · refine splitLegalPair_callsOk target a b xs _ fun _ _ => ?_
                split
                · exact legalExtractLane_callsOk target e a i _ k hk
                · exact legalExtractLane_callsOk target e b _ _ k hk
            · refine splitLegalPair_callsOk target a b xs _ fun _ _ => ?_
              split
              · exact legalExtractLane_callsOk target e a i _ k hk
              · exact legalExtractLane_callsOk target e b _ _ k hk
          · refine splitLegalPair_callsOk target a b xs _ fun _ _ => ?_
            split
            · exact legalExtractLane_callsOk target e a i _ k hk
            · exact legalExtractLane_callsOk target e b _ _ k hk
        · exact hk _
      · exact hk _

private theorem legalInsertLane_callsOk (target : LegalTarget) (e : Ty)
    (ys : Tup UArg (target.legalTys e)) :
    ∀ (v : Ty) (i : Nat) (xs : Tup UArg (target.legalTys v))
      (k : Tup UArg (target.legalTys v) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalInsertLane target e ys v i xs k).callsOk allowed exits
  | .bool, _, _, _, hk | .bits _, _, _, _, hk | .float _, _, _, _, hk => by
    dsimp only [legalInsertLane]; split
    · split <;> exact hk _
    · exact hk _
  | .pair a b, i, xs, k, hk => by
    dsimp only [legalInsertLane]; split
    · split <;> exact hk _
    · split
      · split
        · split
          · split
            · split
              · dsimp only [Expr.callsOk]; exact hk _
              · refine splitLegalPair_callsOk target a b xs _ fun _ _ => ?_
                split
                · exact legalInsertLane_callsOk target e ys a i _ _ fun _ =>
                    combineLegalPair_callsOk target a b _ _ k hk
                · exact legalInsertLane_callsOk target e ys b _ _ _ fun _ =>
                    combineLegalPair_callsOk target a b _ _ k hk
            · refine splitLegalPair_callsOk target a b xs _ fun _ _ => ?_
              split
              · exact legalInsertLane_callsOk target e ys a i _ _ fun _ =>
                  combineLegalPair_callsOk target a b _ _ k hk
              · exact legalInsertLane_callsOk target e ys b _ _ _ fun _ =>
                  combineLegalPair_callsOk target a b _ _ k hk
          · refine splitLegalPair_callsOk target a b xs _ fun _ _ => ?_
            split
            · exact legalInsertLane_callsOk target e ys a i _ _ fun _ =>
                combineLegalPair_callsOk target a b _ _ k hk
            · exact legalInsertLane_callsOk target e ys b _ _ _ fun _ =>
                combineLegalPair_callsOk target a b _ _ k hk
        · exact hk _
      · exact hk _

private theorem scalarPermdOne_callsOk (w : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 idx : UArg (.bits w))
    (cont : UArg (.bits w) → UExpr rs)
    (hk : ∀ res, (cont res).callsOk allowed exits) :
    (scalarPermdOne w s0 s1 s2 s3 s4 s5 s6 s7 idx cont).callsOk allowed exits :=
  hk _

private theorem packLeavesToWords64_go_callsOk (target : LegalTarget) :
    ∀ (u : Ty) (xs : Tup UArg (target.leafTys u)) (ws : List (UArg i64)) (acc : UArg i64)
      (accBits : Nat) (k : List (UArg i64) → UArg i64 → Nat → UExpr rs),
      (∀ ws' acc' bits', (k ws' acc' bits').callsOk allowed exits) →
      (packLeavesToWords64.go target u xs ws acc accBits k).callsOk allowed exits
  | .bool, (_, ()), _, _, _, _, hk | .bits _, (_, ()), _, _, _, _, hk
  | .float _, (_, ()), _, _, _, _, hk => by dsimp only [packLeavesToWords64.go]; solve_legal_cps hk
  | .pair a b, _, ws, acc, accBits, k, hk => by
    dsimp only [packLeavesToWords64.go]
    exact packLeavesToWords64_go_callsOk target a _ ws acc accBits _ fun _ _ _ =>
      packLeavesToWords64_go_callsOk target b _ _ _ _ k hk

private theorem packLeavesToWords64_callsOk (target : LegalTarget) (t : Ty)
    (leaves : Tup UArg (target.leafTys t)) (k : List (UArg i64) → UExpr rs)
    (hk : ∀ res, (k res).callsOk allowed exits) :
    (packLeavesToWords64 target t leaves k).callsOk allowed exits :=
  packLeavesToWords64_go_callsOk target t leaves [] (.imm 0#64) 0 _ fun _ _ _ => by
    split <;> exact hk _

private theorem unpackWords64ToLeaves_callsOk (target : LegalTarget) (words : List (UArg i64)) :
    ∀ (off : Nat) (u : Ty) (k : Tup UArg (target.leafTys u) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (unpackWords64ToLeaves target words off u k).callsOk allowed exits
  | _, .bool, _, hk => extractBitsFromWords64_callsOk fun _ => hk _
  | _, .bits _, k, hk => by
    dsimp only [unpackWords64ToLeaves]; split; · exact hk _
    · exact extractBitsFromWords64_callsOk fun _ => by solve_calls_cps hk
  | _, .float _, k, hk => extractBitsFromWords64_callsOk fun _ => by solve_calls_cps hk
  | off, .pair a b, k, hk =>
    unpackWords64ToLeaves_callsOk target words off a _ fun _ =>
      unpackWords64ToLeaves_callsOk target words (off + a.size) b _ fun _ => hk _

private theorem loadByteChunksToWords64_callsOk (ptr : UArg i64) :
    ∀ (byteOff : Nat) (cs : List Nat) (ws : List (UArg i64)) (acc : UArg i64) (accBits : Nat)
      (k : List (UArg i64) → UExpr rs), (∀ res, (k res).callsOk allowed exits) →
      (loadByteChunksToWords64 ptr byteOff cs ws acc accBits k).callsOk allowed exits
  | _, [], _, _, _, _, hk => by dsimp only [loadByteChunksToWords64]; split <;> exact hk _
  | byteOff, c :: cs, _, _, _, k, hk => by
    dsimp only [loadByteChunksToWords64]
    have hrec : ∀ ws' acc' bits',
        (loadByteChunksToWords64 ptr (byteOff + c) cs ws' acc' bits' k).callsOk allowed exits :=
      fun ws' acc' bits' =>
        loadByteChunksToWords64_callsOk ptr (byteOff + c) cs ws' acc' bits' k hk
    repeat' (first
      | exact pushLeafWord64_callsOk hrec | dsimp only [Expr.callsOk] | split)

private theorem storeByteChunksFromWords64_callsOk (words : List (UArg i64)) (ptr : UArg i64) :
    ∀ (byteOff : Nat) (cs : List Nat) (k : UExpr rs), k.callsOk allowed exits →
      (storeByteChunksFromWords64 words ptr byteOff cs k).callsOk allowed exits
  | _, [], _, hk => hk
  | byteOff, c :: cs, k, hk => by
    dsimp only [storeByteChunksFromWords64]
    refine extractBitsFromWords64_callsOk fun _ => ?_
    have ih := storeByteChunksFromWords64_callsOk words ptr (byteOff + c) cs k hk
    repeat' (first | exact ih | (dsimp only [Expr.callsOk]; exact ih) | split)

private theorem emitLoadBits_go_callsOk (n w : Nat) (ptr : UArg i64) (k : UArg (.bits w) → UExpr rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    ∀ (byteOff : Nat) (cs : List Nat) (acc : Option (UArg (.bits w))),
      (emitLoadBits.go n w ptr k byteOff cs acc).callsOk allowed exits
  | _, [], none => hk _
  | _, [], some _ => emitMaskToN_callsOk hk
  | byteOff, c :: rest, acc => by
    dsimp only [emitLoadBits.go]
    have hgo : ∀ acc', (emitLoadBits.go n w ptr k (byteOff + c) rest acc').callsOk allowed exits :=
      fun acc' => emitLoadBits_go_callsOk n w ptr k hk (byteOff + c) rest acc'
    cases acc <;>
      repeat' (first
        | exact hgo _ | (dsimp only [Expr.callsOk]; exact hgo _)
        | (dsimp only [Expr.callsOk]; try intro _)
        | (refine callsOk_ite (fun _ => ?_) (fun _ => ?_))
        | (refine callsOk_dite (fun _ => ?_) (fun _ => ?_)))

private theorem emitLoadBits_callsOk (bitWidths : List Nat) (n w : Nat) (ptr : UArg i64)
    (k : UArg (.bits w) → UExpr rs) (hk : ∀ r, (k r).callsOk allowed exits) :
    (emitLoadBits bitWidths n w ptr k).callsOk allowed exits := by
  dsimp only [emitLoadBits]; split; · exact hk _
  · exact emitLoadBits_go_callsOk n w ptr k hk 0 _ none

private theorem emitStoreBits_go_callsOk (w : Nat) (v : UArg (.bits w)) (ptr : UArg i64)
    (k : UExpr rs) (hk : k.callsOk allowed exits) :
    ∀ (byteOff : Nat) (cs : List Nat), (emitStoreBits.go w v ptr k byteOff cs).callsOk allowed exits
  | _, [] => hk
  | byteOff, c :: rest => by
    dsimp only [emitStoreBits.go]
    have hgo := emitStoreBits_go_callsOk w v ptr k hk (byteOff + c) rest
    repeat' (first
      | exact hgo | (dsimp only [Expr.callsOk]; exact hgo)
      | (dsimp only [Expr.callsOk]; try intro _)
      | (refine callsOk_ite (fun _ => ?_) (fun _ => ?_))
      | (refine callsOk_dite (fun _ => ?_) (fun _ => ?_)))

private theorem emitStoreBits_callsOk (bitWidths : List Nat) (n w : Nat) (v : UArg (.bits w))
    (ptr : UArg i64) (k : UExpr rs) (hk : k.callsOk allowed exits) :
    (emitStoreBits bitWidths n w v ptr k).callsOk allowed exits := by
  dsimp only [emitStoreBits]; split; · exact hk
  · exact emitStoreBits_go_callsOk w v ptr k hk 0 _

private theorem dwords4ToBytes16_callsOk {d0 d1 d2 d3 : UArg i32} {k : List (UArg i8) → UExpr rs}
    (hk : ∀ bs, (k bs).callsOk allowed exits) :
    (dwords4ToBytes16 d0 d1 d2 d3 k).callsOk allowed exits := by
  unfold dwords4ToBytes16; solve_legal_cps hk

private theorem bytes16ToDwords4_callsOk {bs : List (UArg i8)}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ d0 d1 d2 d3, (k d0 d1 d2 d3).callsOk allowed exits) :
    (bytes16ToDwords4 bs k).callsOk allowed exits := by
  unfold bytes16ToDwords4; solve_legal_cps hk

private theorem scalarBlendw128_callsOk {imm : BitVec 8} {a0 a1 a2 a3 b0 b1 b2 b3 : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) :
    (scalarBlendw128 imm a0 a1 a2 a3 b0 b1 b2 b3 k).callsOk allowed exits := by
  unfold scalarBlendw128; solve_legal_cps hk

private theorem scalarAlignr128_callsOk {imm : BitVec 8} {h0 h1 h2 h3 l0 l1 l2 l3 : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) :
    (scalarAlignr128 imm h0 h1 h2 h3 l0 l1 l2 l3 k).callsOk allowed exits := by
  unfold scalarAlignr128
  exact dwords4ToBytes16_callsOk fun _ =>
    dwords4ToBytes16_callsOk fun _ => bytes16ToDwords4_callsOk hk

private theorem scalarShufb128_mux_callsOk (idx : UArg i8) :
    ∀ (bs : List (UArg i8)) (j : Nat) (k : UArg i8 → UExpr rs),
      (∀ r, (k r).callsOk allowed exits) →
      (scalarShufb128.muxBytes idx bs j k).callsOk allowed exits
  | [], _, _, hk | [_], _, _, hk => hk _
  | _ :: _ :: _, j, k, hk =>
    scalarShufb128_mux_callsOk idx _ (j + 1) _ fun _ => by dsimp only [Expr.callsOk]; exact hk _

private theorem scalarShufb128_doBytes_step {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (k : Arg V i32 → Arg V i32 → Arg V i32 → Arg V i32 → Expr V L rs)
    (abs mbs : List (Arg V i8)) (i : Nat) (acc : List (Arg V i8)) :
    scalarShufb128.doBytes k abs mbs i acc =
      if _ : i ≥ 16 then bytes16ToDwords4 acc k
      else
        let mb := mbs.getD i (.imm 0#8)
        .let_ (op2 (.slt i8) mb (.imm 0#8)) fun (neg, ()) =>
        .let_ (op2 (.and i8) mb (.imm 15#8)) fun (idx, ()) =>
        scalarShufb128.muxBytes (.var idx) abs 0 fun sel =>
        .let_ (op3 (.select i8) (.var neg) (.imm 0#8) sel) fun (res, ()) =>
        scalarShufb128.doBytes k abs mbs (i + 1) (acc ++ [.var res]) := by
  delta scalarShufb128.doBytes scalarShufb128.doBytes._unary; exact WellFounded.Nat.fix_eq _ _ _

private theorem scalarShufb128_doBytes_callsOk
    (k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs)
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) (abs mbs : List (UArg i8)) :
    ∀ (d i : Nat), 16 - i ≤ d → ∀ acc,
      (scalarShufb128.doBytes k abs mbs i acc).callsOk allowed exits
  | 0, i, hd, _ => by
    have hge : i ≥ 16 := by omega
    rw [scalarShufb128_doBytes_step]; simp only [hge, ↓reduceDIte]
    exact bytes16ToDwords4_callsOk hk
  | d + 1, i, hd, _ => by
    rw [scalarShufb128_doBytes_step]
    by_cases hge : i ≥ 16
    · simp only [hge, ↓reduceDIte]; exact bytes16ToDwords4_callsOk hk
    · simp only [hge, ↓reduceDIte, Expr.callsOk]
      exact scalarShufb128_mux_callsOk _ abs 0 _ fun _ => by
        dsimp only [Expr.callsOk]
        exact scalarShufb128_doBytes_callsOk k hk abs mbs d (i + 1) (by omega) _

private theorem scalarShufb128_callsOk {a0 a1 a2 a3 m0 m1 m2 m3 : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) :
    (scalarShufb128 a0 a1 a2 a3 m0 m1 m2 m3 k).callsOk allowed exits := by
  unfold scalarShufb128
  exact dwords4ToBytes16_callsOk fun abs => dwords4ToBytes16_callsOk fun mbs =>
    scalarShufb128_doBytes_callsOk k hk abs mbs 16 0 (Nat.le_refl _) []

private theorem emitShaRound_callsOk {a b c d e f g h wk : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UArg i32 → UArg i32 → UArg i32 → UArg i32 →
      UExpr rs}
    (hk : ∀ a' b' c' d' e' f' g' h', (k a' b' c' d' e' f' g' h').callsOk allowed exits) :
    (emitShaRound a b c d e f g h wk k).callsOk allowed exits := by
  unfold emitShaRound emitShaSigma0 emitShaSigma1 emitAdd32; solve_legal_cps hk

private theorem scalarSha256rnds2_callsOk
    {cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3 wk0 wk1 wk2 wk3 : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) :
    (scalarSha256rnds2 cd0 cd1 cd2 cd3 ab0 ab1 ab2 ab3
      wk0 wk1 wk2 wk3 k).callsOk allowed exits := by
  unfold scalarSha256rnds2
  exact emitShaRound_callsOk fun _ _ _ _ _ _ _ _ =>
    emitShaRound_callsOk fun _ _ _ _ _ _ _ _ => hk _ _ _ _

private theorem scalarSha256msg1_callsOk {a0 a1 a2 a3 b0 b1 b2 b3 : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) :
    (scalarSha256msg1 a0 a1 a2 a3 b0 b1 b2 b3 k).callsOk allowed exits := by
  unfold scalarSha256msg1 emitShaSig0 emitAdd32; solve_legal_cps hk

private theorem scalarSha256msg2_callsOk {s0 s1 s2 s3 w0 w1 w2 w3 : UArg i32}
    {k : UArg i32 → UArg i32 → UArg i32 → UArg i32 → UExpr rs}
    (hk : ∀ r0 r1 r2 r3, (k r0 r1 r2 r3).callsOk allowed exits) :
    (scalarSha256msg2 s0 s1 s2 s3 w0 w1 w2 w3 k).callsOk allowed exits := by
  unfold scalarSha256msg2 emitShaSig1 emitAdd32; solve_legal_cps hk

end BaseCallsMore

section TreeCalls

variable (target : LegalTarget) {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}

private theorem legalUnaryTree_goS_callsOk
    {onBool : Arg (fun _ => Unit) .bool →
      (Arg (fun _ => Unit) .bool → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onBits : (n : Nat) → Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      (Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
        Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onFloat : (f : Fmt) → Arg (fun _ => Unit) (.float f) →
      (Arg (fun _ => Unit) (.float f) → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hb : ∀ x cont, (∀ r, (cont r).callsOk allowed exits) → (onBool x cont).callsOk allowed exits)
    (hn : ∀ n x cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBits n x cont).callsOk allowed exits)
    (hf : ∀ f x cont, (∀ r, (cont r).callsOk allowed exits) →
      (onFloat f x cont).callsOk allowed exits) :
    ∀ (u : Ty) (fx : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (c : Tup (Arg (fun _ => Unit)) (target.leafTys u) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (c res).callsOk allowed exits) →
      (legalUnaryTree.goS target onBool onBits onFloat u fx c).callsOk allowed exits
  | .bool, (x, ()), _, hc => hb x _ fun _ => hc _
  | .bits n, (x, ()), _, hc => hn n x _ fun _ => hc _
  | .float f, (x, ()), _, hc => hf f x _ fun _ => hc _
  | .pair u1 u2, _, _, hc =>
    legalUnaryTree_goS_callsOk hb hn hf u1 _ _ fun _ =>
      legalUnaryTree_goS_callsOk hb hn hf u2 _ _ fun _ => hc _

private theorem legalUnaryTree_callsOk
    (mkCode : (u : Ty) → OpCode [u] [u]) (vecSupported : (u : Ty) → Bool)
    {onBool : Arg (fun _ => Unit) .bool →
      (Arg (fun _ => Unit) .bool → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onBits : (n : Nat) → Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      (Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
        Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onFloat : (f : Fmt) → Arg (fun _ => Unit) (.float f) →
      (Arg (fun _ => Unit) (.float f) → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hb : ∀ x cont, (∀ r, (cont r).callsOk allowed exits) → (onBool x cont).callsOk allowed exits)
    (hn : ∀ n x cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBits n x cont).callsOk allowed exits)
    (hf : ∀ f x cont, (∀ r, (cont r).callsOk allowed exits) →
      (onFloat f x cont).callsOk allowed exits) :
    ∀ (t : Ty) (xs : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalUnaryTree target mkCode vecSupported onBool onBits onFloat t xs k).callsOk allowed exits
  | .bool, (x, ()), _, hk => hb x _ fun _ => hk _
  | .bits n, (x, ()), _, hk => hn n x _ fun _ => hk _
  | .float f, (x, ()), _, hk => hf f x _ fun _ => hk _
  | .pair t1 t2, xs, k, hk => by
    dsimp only [legalUnaryTree]
    split
    · split
      · exact hk _
      · exact splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
          legalUnaryTree_goS_callsOk target hb hn hf (.pair t1 t2) _ _ fun _ =>
            packLeavesToLegal_callsOk target (.pair t1 t2) _ k hk
    · exact legalUnaryTree_callsOk mkCode vecSupported hb hn hf t1 _ _ fun _ =>
        legalUnaryTree_callsOk mkCode vecSupported hb hn hf t2 _ _ fun _ => hk _

private theorem legalBswapTree_callsOk (t : Ty)
    (xs : Tup (Arg (fun _ => Unit)) (target.legalTys t))
    (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ res, (k res).callsOk allowed exits) :
    (legalBswapTree target t xs k).callsOk allowed exits := by
  dsimp only [legalBswapTree]
  refine legalUnaryTree_callsOk target _ _ ?_ ?_ ?_ t xs k hk
  · intro _ _ h; exact h _
  · intro _ _ _ h; solve_legal_cps h
  · intro _ _ _ h; solve_calls_cps h

private theorem legalTernaryTree_goS_callsOk
    {onBool : Arg (fun _ => Unit) .bool → Arg (fun _ => Unit) .bool →
      Arg (fun _ => Unit) .bool →
      (Arg (fun _ => Unit) .bool → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onBits : (n : Nat) → Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      (Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
        Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onFloat : (f : Fmt) → Arg (fun _ => Unit) (.float f) →
      Arg (fun _ => Unit) (.float f) → Arg (fun _ => Unit) (.float f) →
      (Arg (fun _ => Unit) (.float f) → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hb : ∀ a b c cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBool a b c cont).callsOk allowed exits)
    (hn : ∀ n a b c cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBits n a b c cont).callsOk allowed exits)
    (hf : ∀ f a b c cont, (∀ r, (cont r).callsOk allowed exits) →
      (onFloat f a b c cont).callsOk allowed exits) :
    ∀ (u : Ty) (fx fy fz : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (c : Tup (Arg (fun _ => Unit)) (target.leafTys u) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (c res).callsOk allowed exits) →
      (legalTernaryTree.goS target onBool onBits onFloat u fx fy fz c).callsOk allowed exits
  | .bool, (_, ()), (_, ()), (_, ()), _, hc => hb _ _ _ _ fun _ => hc _
  | .bits n, (_, ()), (_, ()), (_, ()), _, hc => hn n _ _ _ _ fun _ => hc _
  | .float f, (_, ()), (_, ()), (_, ()), _, hc => hf f _ _ _ _ fun _ => hc _
  | .pair u1 u2, _, _, _, _, hc =>
    legalTernaryTree_goS_callsOk hb hn hf u1 _ _ _ _ fun _ =>
      legalTernaryTree_goS_callsOk hb hn hf u2 _ _ _ _ fun _ => hc _

private theorem legalTernaryTree_callsOk
    (mkCode : (u : Ty) → OpCode [u, u, u] [u]) (vecSupported : (u : Ty) → Bool)
    {onBool : Arg (fun _ => Unit) .bool → Arg (fun _ => Unit) .bool →
      Arg (fun _ => Unit) .bool →
      (Arg (fun _ => Unit) .bool → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onBits : (n : Nat) → Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      (Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
        Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onFloat : (f : Fmt) → Arg (fun _ => Unit) (.float f) →
      Arg (fun _ => Unit) (.float f) → Arg (fun _ => Unit) (.float f) →
      (Arg (fun _ => Unit) (.float f) → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hb : ∀ a b c cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBool a b c cont).callsOk allowed exits)
    (hn : ∀ n a b c cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBits n a b c cont).callsOk allowed exits)
    (hf : ∀ f a b c cont, (∀ r, (cont r).callsOk allowed exits) →
      (onFloat f a b c cont).callsOk allowed exits) :
    ∀ (t : Ty) (xs ys zs : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalTernaryTree target mkCode vecSupported onBool onBits onFloat t xs ys zs k).callsOk
        allowed exits
  | .bool, (_, ()), (_, ()), (_, ()), _, hk => hb _ _ _ _ fun _ => hk _
  | .bits n, (_, ()), (_, ()), (_, ()), _, hk => hn n _ _ _ _ fun _ => hk _
  | .float f, (_, ()), (_, ()), (_, ()), _, hk => hf f _ _ _ _ fun _ => hk _
  | .pair t1 t2, xs, ys, zs, k, hk => by
    dsimp only [legalTernaryTree]
    split
    · split
      · exact hk _
      · exact splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
          splitLegalToLeaves_callsOk target (.pair t1 t2) ys _ fun _ =>
            splitLegalToLeaves_callsOk target (.pair t1 t2) zs _ fun _ =>
              legalTernaryTree_goS_callsOk target hb hn hf (.pair t1 t2) _ _ _ _ fun _ =>
                packLeavesToLegal_callsOk target (.pair t1 t2) _ k hk
    · exact legalTernaryTree_callsOk mkCode vecSupported hb hn hf t1 _ _ _ _ fun _ =>
        legalTernaryTree_callsOk mkCode vecSupported hb hn hf t2 _ _ _ _ fun _ => hk _

private theorem legalBinTree_goS_callsOk
    {onBool : Arg (fun _ => Unit) .bool → Arg (fun _ => Unit) .bool →
      (Arg (fun _ => Unit) .bool → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onBits : (n : Nat) → Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      (Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
        Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onFloat : (f : Fmt) → Arg (fun _ => Unit) (.float f) →
      Arg (fun _ => Unit) (.float f) →
      (Arg (fun _ => Unit) (.float f) → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hb : ∀ a b cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBool a b cont).callsOk allowed exits)
    (hn : ∀ n a b cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBits n a b cont).callsOk allowed exits)
    (hf : ∀ f a b cont, (∀ r, (cont r).callsOk allowed exits) →
      (onFloat f a b cont).callsOk allowed exits) :
    ∀ (u : Ty) (fx fy : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (c : Tup (Arg (fun _ => Unit)) (target.leafTys u) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (c res).callsOk allowed exits) →
      (legalBinTree.goS target onBool onBits onFloat u fx fy c).callsOk allowed exits
  | .bool, (_, ()), (_, ()), _, hc => hb _ _ _ fun _ => hc _
  | .bits n, (_, ()), (_, ()), _, hc => hn n _ _ _ fun _ => hc _
  | .float f, (_, ()), (_, ()), _, hc => hf f _ _ _ fun _ => hc _
  | .pair u1 u2, _, _, _, hc =>
    legalBinTree_goS_callsOk hb hn hf u1 _ _ _ fun _ =>
      legalBinTree_goS_callsOk hb hn hf u2 _ _ _ fun _ => hc _

private theorem legalBinTree_callsOk
    (mkCode : (u : Ty) → OpCode [u, u] [u]) (vecSupported : (u : Ty) → Bool → Bool)
    {onBool : Arg (fun _ => Unit) .bool → Arg (fun _ => Unit) .bool →
      (Arg (fun _ => Unit) .bool → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onBits : (n : Nat) → Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      (Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
        Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    {onFloat : (f : Fmt) → Arg (fun _ => Unit) (.float f) →
      Arg (fun _ => Unit) (.float f) →
      (Arg (fun _ => Unit) (.float f) → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs}
    (unifRhs : (u : Ty) → Arg (LVar target (fun _ => Unit)) u → Bool)
    (hb : ∀ a b cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBool a b cont).callsOk allowed exits)
    (hn : ∀ n a b cont, (∀ r, (cont r).callsOk allowed exits) →
      (onBits n a b cont).callsOk allowed exits)
    (hf : ∀ f a b cont, (∀ r, (cont r).callsOk allowed exits) →
      (onFloat f a b cont).callsOk allowed exits) :
    ∀ (t : Ty) (xs ys : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (rawRhs : Option (Arg (LVar target (fun _ => Unit)) t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalBinTree target mkCode vecSupported onBool onBits onFloat unifRhs t xs ys rawRhs
        k).callsOk allowed exits
  | .bool, (_, ()), (_, ()), _, _, hk => hb _ _ _ fun _ => hk _
  | .bits n, (_, ()), (_, ()), _, _, hk => hn n _ _ _ fun _ => hk _
  | .float f, (_, ()), (_, ()), _, _, hk => hf f _ _ _ fun _ => hk _
  | .pair t1 t2, xs, ys, rawRhs, k, hk => by
    dsimp only [legalBinTree]
    split
    · split
      · exact hk _
      · have hnone : (splitLegalToLeaves target (.pair t1 t2) xs fun fx =>
            splitLegalToLeaves target (.pair t1 t2) ys fun fy =>
              legalBinTree.goS target onBool onBits onFloat (.pair t1 t2) fx fy fun fres =>
                packLeavesToLegal target (.pair t1 t2) fres k).callsOk allowed exits :=
          splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
            splitLegalToLeaves_callsOk target (.pair t1 t2) ys _ fun _ =>
              legalBinTree_goS_callsOk target hb hn hf (.pair t1 t2) _ _ _ fun _ =>
                packLeavesToLegal_callsOk target (.pair t1 t2) _ k hk
        cases rawRhs with
        | none =>
          cases opShiftKind (mkCode (.pair t1 t2)) with
          | none => exact hnone
          | some sb => cases sb <;> exact hnone
        | some rhs =>
          cases opShiftKind (mkCode (.pair t1 t2)) with
          | none => exact hnone
          | some sb =>
            cases sb <;> cases rhs <;> try exact hnone
            all_goals
              dsimp only
              cases uniformShiftLeaf? (.pair t1 t2) _ with
              | none => exact hnone
              | some val =>
                rcases val with ⟨w, s⟩
                split
                · rename_i heq; dsimp only at heq
                  split at heq
                  · cases heq; exact hk _
                  · split at heq
                    · cases heq; try dsimp only [Expr.callsOk]; exact hk _
                    · cases heq
                · exact hnone
    · exact legalBinTree_callsOk mkCode vecSupported unifRhs hb hn hf t1 _ _ none _ fun _ =>
        legalBinTree_callsOk mkCode vecSupported unifRhs hb hn hf t2 _ _ none _ fun _ => hk _

private theorem legalBitsArith_callsOk (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n])
    (a b : Arg (fun _ => Unit) (.bits (target.widenWidth n)))
    (k : Arg (fun _ => Unit) (.bits (target.widenWidth n)) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (legalBitsArith target n code a b k).callsOk allowed exits := by
  dsimp only [legalBitsArith]
  refine callsOk_ite (fun _ => hk _) (fun _ => ?_)
  cases code with
  | add _ | sub _ | mul _ =>
    exact callsOk_let fun _ => emitMaskToN_callsOk hk
  | and _ | or _ | xor _ =>
    exact callsOk_let fun _ => hk _
  | shl _ | lshr _ =>
    refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
    refine emitCountMod_callsOk fun _ => ?_
    dsimp only [Expr.callsOk]
    first | exact hk _ | exact emitMaskToN_callsOk hk
  | ashr _ =>
    refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
    exact emitCountMod_callsOk fun _ =>
      emitSextToW_callsOk fun _ => by dsimp only [Expr.callsOk]; exact emitMaskToN_callsOk hk
  | rotl _ | rotr _ =>
    refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
    refine emitCountMod_callsOk fun _ => ?_
    dsimp only [Expr.callsOk]
    exact emitMaskToN_callsOk hk
  | _ => exact trivial

private theorem legalCmpTree_goMask_callsOk (o : CmpOp) :
    ∀ (u : Ty) (fx fy : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (c : Tup (Arg (fun _ => Unit)) (target.leafTys u.mask) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (c res).callsOk allowed exits) →
      (legalCmpTree.goMask target o u fx fy c).callsOk allowed exits := by
  intro u
  induction u with
  | bool =>
    intro (_, ()) (_, ()) k hc
    dsimp only [legalCmpTree.goMask]; solve_legal_cps hc
  | bits n =>
    intro (_, ()) (_, ()) k hc
    dsimp only [legalCmpTree.goMask]
    refine callsOk_ite (fun _ => hc _) (fun _ => ?_)
    refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hc _) (fun _ => ?_)
    cases o <;> dsimp only <;> refine callsOk_ite (fun _ => ?_) (fun _ => ?_) <;> first
      | (dsimp only [Expr.callsOk]; exact hc _)
      | exact emitSextToW_callsOk fun _ => emitSextToW_callsOk fun _ => by
          dsimp only [Expr.callsOk]; exact hc _
  | float f => intro (_, ()) (_, ()) k hc; dsimp only [legalCmpTree.goMask]; solve_calls_cps hc
  | pair u1 u2 ih1 ih2 =>
    intro fx fy k hc
    exact ih1 _ _ _ fun _ => ih2 _ _ _ fun _ => hc _

private theorem legalCmpTree_callsOk (o : CmpOp) :
    ∀ (t : Ty) (xs ys : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t.mask) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalCmpTree target o t xs ys k).callsOk allowed exits := by
  intro t
  induction t with
  | bool =>
    intro (_, ()) (_, ()) k hk
    dsimp only [legalCmpTree]; solve_legal_cps hk
  | bits n =>
    intro (_, ()) (_, ()) k hk
    dsimp only [legalCmpTree]
    refine callsOk_ite (fun _ => hk _) (fun _ => ?_)
    refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
    cases o <;> dsimp only <;> refine callsOk_ite (fun _ => ?_) (fun _ => ?_) <;> first
      | (dsimp only [Expr.callsOk]; exact hk _)
      | exact emitSextToW_callsOk fun _ => emitSextToW_callsOk fun _ => by
          dsimp only [Expr.callsOk]; exact hk _
  | float f => intro (_, ()) (_, ()) k hk; dsimp only [legalCmpTree]; solve_calls_cps hk
  | pair t1 t2 _ _ =>
    intro xs ys k hk
    exact splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
      splitLegalToLeaves_callsOk target (.pair t1 t2) ys _ fun _ =>
        legalCmpTree_goMask_callsOk target o (.pair t1 t2) _ _ _ fun _ =>
          packLeavesToLegal_callsOk target (Ty.mask (.pair t1 t2)) _ k hk

private theorem legalSelectTree_goSel_callsOk (c : Arg (fun _ => Unit) .bool) :
    ∀ (u : Ty) (fx fy : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (k : Tup (Arg (fun _ => Unit)) (target.leafTys u) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalSelectTree.goSel target c u fx fy k).callsOk allowed exits
  | .bool, (_, ()), (_, ()), _, hk => by
    dsimp only [legalSelectTree.goSel]; split
    · exact hk _
    · exact emitBoolSelect_callsOk fun _ => hk _
  | .bits n, (_, ()), (_, ()), _, hk => hk _
  | .float _f, (_, ()), (_, ()), _, hk => hk _
  | .pair u1 u2, _, _, _, hk =>
    legalSelectTree_goSel_callsOk c u1 _ _ _ fun _ =>
      legalSelectTree_goSel_callsOk c u2 _ _ _ fun _ => hk _

private theorem legalSelectTree_callsOk (c : Arg (fun _ => Unit) .bool) :
    ∀ (t : Ty) (xs ys : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalSelectTree target c t xs ys k).callsOk allowed exits
  | .bool, (_, ()), (_, ()), _, hk => by
    dsimp only [legalSelectTree]; split
    · exact hk _
    · exact emitBoolSelect_callsOk fun _ => hk _
  | .bits n, (_, ()), (_, ()), _, hk => hk _
  | .float _f, (_, ()), (_, ()), _, hk => hk _
  | .pair t1 t2, xs, ys, k, hk =>
    splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
      splitLegalToLeaves_callsOk target (.pair t1 t2) ys _ fun _ =>
        legalSelectTree_goSel_callsOk target c (.pair t1 t2) _ _ _ fun _ =>
          packLeavesToLegal_callsOk target (.pair t1 t2) _ k hk

private theorem legalBlendTree_goBlend_callsOk :
    ∀ (u : Ty) (fm : Tup (Arg (fun _ => Unit)) (target.leafTys u.mask))
      (fx fy : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (k : Tup (Arg (fun _ => Unit)) (target.leafTys u) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalBlendTree.goBlend target u fm fx fy k).callsOk allowed exits
  | .bool, (_, ()), (_, ()), (_, ()), _, hk => by
    dsimp only [legalBlendTree.goBlend]; split
    · exact hk _
    · exact emitBoolSelect_callsOk fun _ => hk _
  | .bits n, (_, ()), (_, ()), (_, ()), _, hk => hk _
  | .float _f, (_, ()), (_, ()), (_, ()), _, hk => hk _
  | .pair u1 u2, _, _, _, _, hk =>
    legalBlendTree_goBlend_callsOk u1 _ _ _ _ fun _ =>
      legalBlendTree_goBlend_callsOk u2 _ _ _ _ fun _ => hk _

private theorem legalBlendTree_callsOk :
    ∀ (t : Ty) (ms : Tup (Arg (fun _ => Unit)) (target.legalTys t.mask))
      (xs ys : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalBlendTree target t ms xs ys k).callsOk allowed exits
  | .bool, (_, ()), (_, ()), (_, ()), _, hk => by
    dsimp only [legalBlendTree]; split
    · exact hk _
    · exact emitBoolSelect_callsOk fun _ => hk _
  | .bits n, (_, ()), (_, ()), (_, ()), _, hk => hk _
  | .float _f, (_, ()), (_, ()), (_, ()), _, hk => hk _
  | .pair t1 t2, ms, xs, ys, k, hk =>
    splitLegalToLeaves_callsOk target (Ty.mask (.pair t1 t2)) ms _ fun _ =>
      splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
        splitLegalToLeaves_callsOk target (.pair t1 t2) ys _ fun _ =>
          legalBlendTree_goBlend_callsOk target (.pair t1 t2) _ _ _ _ fun _ =>
            packLeavesToLegal_callsOk target (.pair t1 t2) _ k hk

private theorem legalFCmpTree_goFCmp_callsOk (o : FCmpOp) :
    ∀ (u : Ty) (fx fy : Tup (Arg (fun _ => Unit)) (target.leafTys u))
      (k : Tup (Arg (fun _ => Unit)) (target.leafTys u.mask) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalFCmpTree.goFCmp target o u fx fy k).callsOk allowed exits
  | .bool, _, _, _, hk => hk _
  | .bits _, _, _, _, hk => hk _
  | .float _f, (_, ()), (_, ()), _, hk => hk _
  | .pair u1 u2, _, _, _, hk =>
    legalFCmpTree_goFCmp_callsOk o u1 _ _ _ fun _ =>
      legalFCmpTree_goFCmp_callsOk o u2 _ _ _ fun _ => hk _

private theorem legalFCmpTree_callsOk (o : FCmpOp) :
    ∀ (t : Ty) (xs ys : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t.mask) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalFCmpTree target o t xs ys k).callsOk allowed exits
  | .bool, _, _, _, hk => hk _
  | .bits _, _, _, _, hk => hk _
  | .float _f, (_, ()), (_, ()), _, hk => hk _
  | .pair t1 t2, xs, ys, k, hk =>
    splitLegalToLeaves_callsOk target (.pair t1 t2) xs _ fun _ =>
      splitLegalToLeaves_callsOk target (.pair t1 t2) ys _ fun _ =>
        legalFCmpTree_goFCmp_callsOk target o (.pair t1 t2) _ _ _ fun _ =>
          packLeavesToLegal_callsOk target (Ty.mask (.pair t1 t2)) _ k hk

private theorem legalSimdScalar128_goWords_callsOk
    (on128 : Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
      Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
      Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
      (Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
        Arg (fun _ => Unit) i32 → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hon : ∀ a0 a1 a2 a3 b0 b1 b2 b3 cont,
      (∀ r0 r1 r2 r3, (cont r0 r1 r2 r3).callsOk allowed exits) →
      (on128 a0 a1 a2 a3 b0 b1 b2 b3 cont).callsOk allowed exits)
    (t : Ty)
    (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ res, (k res).callsOk allowed exits) :
    ∀ (wx wy acc : List (Arg (fun _ => Unit) i64)),
      (legalSimdScalar128.goWords target on128 t k wx wy acc).callsOk allowed exits
  | _ :: _ :: _, _ :: _ :: _, _ =>
    words2ToDwords4_callsOk fun _ _ _ _ =>
      words2ToDwords4_callsOk fun _ _ _ _ =>
        hon _ _ _ _ _ _ _ _ _ fun _ _ _ _ =>
          dwords4ToWords2_callsOk fun w0 w1 =>
            legalSimdScalar128_goWords_callsOk on128 hon t k hk _ _ (_ ++ [w0, w1])
  | [], _, acc | [_], _, acc | _ :: _ :: _, [], acc | _ :: _ :: _, [_], acc =>
    unpackWords64ToLeaves_callsOk target acc 0 t _ fun _ =>
      packLeavesToLegal_callsOk target t _ k hk

private theorem legalSimdScalar128_callsOk
    (on128 : Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
      Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
      Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
      (Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 → Arg (fun _ => Unit) i32 →
        Arg (fun _ => Unit) i32 → Expr (fun _ => Unit) (fun _ => Unit) rs) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hon : ∀ a0 a1 a2 a3 b0 b1 b2 b3 cont,
      (∀ r0 r1 r2 r3, (cont r0 r1 r2 r3).callsOk allowed exits) →
      (on128 a0 a1 a2 a3 b0 b1 b2 b3 cont).callsOk allowed exits)
    (t : Ty) (xs ys : Tup (Arg (fun _ => Unit)) (target.legalTys t))
    (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
      Expr (fun _ => Unit) (fun _ => Unit) rs)
    (hk : ∀ res, (k res).callsOk allowed exits) :
    (legalSimdScalar128 target on128 t xs ys k).callsOk allowed exits :=
  splitLegalToLeaves_callsOk target t xs _ fun _ =>
    splitLegalToLeaves_callsOk target t ys _ fun _ =>
      packLeavesToWords64_callsOk target t _ _ fun _ =>
        packLeavesToWords64_callsOk target t _ _ fun _ =>
          legalSimdScalar128_goWords_callsOk target on128 hon t k hk _ _ []

private theorem legalShufd_callsOk (imm : BitVec 8) :
    ∀ (t : Ty) (xs : Tup (Arg (fun _ => Unit)) (target.legalTys t))
      (k : Tup (Arg (fun _ => Unit)) (target.legalTys t) →
        Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalShufd target imm t xs k).callsOk allowed exits
  | t, xs, k, hk => by
    cases t with
    | bool | bits _ | float _ =>
      dsimp only [legalShufd]
      refine callsOk_ite (fun _ => hk _) (fun _ => ?_)
      exact legalSimdScalar128_callsOk target _ (fun _ _ _ _ _ _ _ _ _ hc => hc _ _ _ _)
        _ xs xs k hk
    | pair a b =>
      dsimp only [legalShufd]
      refine callsOk_ite (fun _ => hk _) (fun _ => ?_)
      refine callsOk_dite (fun _ => ?_) (fun _ => ?_)
      · refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
        exact legalSimdScalar128_callsOk target _ (fun _ _ _ _ _ _ _ _ _ hc => hc _ _ _ _)
          (.pair a b) xs xs k hk
      · refine callsOk_dite (fun _ => ?_) (fun _ => ?_)
        · exact legalShufd_callsOk imm a _ _ fun _ =>
            legalShufd_callsOk imm b _ _ fun _ => hk _
        · exact legalSimdScalar128_callsOk target _ (fun _ _ _ _ _ _ _ _ _ hc => hc _ _ _ _)
            (.pair a b) xs xs k hk

local macro "solve_simd128_bin" targ:ident unfoldFn:tactic lem:ident rec:term : tactic =>
  `(tactic| (
    intro t xs ys k hk
    cases t with
    | bool | bits _ | float _ =>
      $unfoldFn
      refine callsOk_ite (fun _ => hk _) (fun _ => ?_)
      exact legalSimdScalar128_callsOk $targ _ (fun _ _ _ _ _ _ _ _ _ hc => $lem hc)
        _ xs ys k hk
    | pair a b =>
      $unfoldFn
      refine callsOk_ite (fun _ => hk _) (fun _ => ?_)
      refine callsOk_dite (fun _ => ?_) (fun _ => ?_)
      · refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
        exact legalSimdScalar128_callsOk $targ _
          (fun _ _ _ _ _ _ _ _ _ hc => $lem hc) (.pair a b) xs ys k hk
      · refine callsOk_dite (fun _ => ?_) (fun _ => ?_)
        · exact $rec a _ _ _ fun _ => $rec b _ _ _ fun _ => hk _
        · exact legalSimdScalar128_callsOk $targ _
            (fun _ _ _ _ _ _ _ _ _ hc => $lem hc) (.pair a b) xs ys k hk))

private theorem legalBlendw_callsOk (imm : BitVec 8) :
    ∀ (t : Ty) (xs ys : Tup UArg (target.legalTys t)) (k : Tup UArg (target.legalTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalBlendw target imm t xs ys k).callsOk allowed exits := by
  solve_simd128_bin target (dsimp only [legalBlendw]) scalarBlendw128_callsOk
    (legalBlendw_callsOk imm)

private theorem legalAlignr_callsOk (imm : BitVec 8) :
    ∀ (t : Ty) (xs ys : Tup UArg (target.legalTys t)) (k : Tup UArg (target.legalTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalAlignr target imm t xs ys k).callsOk allowed exits := by
  solve_simd128_bin target (dsimp only [legalAlignr]) scalarAlignr128_callsOk
    (legalAlignr_callsOk imm)

private theorem legalShufb_callsOk :
    ∀ (t : Ty) (xs ys : Tup UArg (target.legalTys t)) (k : Tup UArg (target.legalTys t) → UExpr rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalShufb target t xs ys k).callsOk allowed exits := by
  solve_simd128_bin target (dsimp only [legalShufb]) scalarShufb128_callsOk legalShufb_callsOk

private theorem legalFloatBit2_callsOk
    (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (mkFOp : (f : Fmt) → OpCode [.float f, .float f] [.float f])
    (f : Fmt) (x y : UArg (.float f)) (k : UArg (.float f) → UExpr rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (legalFloatBit2 target mkOp mkFOp f x y k).callsOk allowed exits := by
  dsimp only [legalFloatBit2]; solve_calls_cps hk

private theorem legalFloatBits2_callsOk
    (mkOp : (w : Nat) → OpCode [.bits w, .bits w] [.bits w])
    (f : Fmt) (x y : UArg (.float f)) (k : UArg (.float f) → UExpr rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (legalFloatBits2 mkOp f x y k).callsOk allowed exits := by
  dsimp only [legalFloatBits2]; solve_calls_cps hk

private theorem legalFloatBits1_callsOk
    (mkOp : (w : Nat) → OpCode [.bits w] [.bits w])
    (f : Fmt) (x : UArg (.float f)) (k : UArg (.float f) → UExpr rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (legalFloatBits1 mkOp f x k).callsOk allowed exits := by
  dsimp only [legalFloatBits1]; solve_calls_cps hk

private theorem legalZextBits_callsOk (m n : Nat)
    (a' : UArg (.bits (target.widenWidth m)))
    (k : Tup (LVar target (fun _ => Unit)) [.bits n] → UExpr rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (legalZextBits target m n a' k).callsOk allowed exits := by
  dsimp only [legalZextBits]; solve_calls_cps hk

private theorem legalTruncBits_callsOk (m n : Nat)
    (a' : UArg (.bits (target.widenWidth m)))
    (k : Tup (LVar target (fun _ => Unit)) [.bits n] → UExpr rs)
    (hk : ∀ r, (k r).callsOk allowed exits) :
    (legalTruncBits target m n a' k).callsOk allowed exits := by
  dsimp only [legalTruncBits]; solve_legal_cps hk

end TreeCalls

local macro "solve_sha_legal" targ:ident lem:ident hk:ident : tactic =>
  `(tactic| (
    dsimp only [legalOp]
    refine callsOk_dite (fun _ => by dsimp only [Expr.callsOk]; exact $hk _) (fun _ => ?_)
    exact splitLegalToLeaves_callsOk $targ _ _ _ fun _ =>
      splitLegalToLeaves_callsOk $targ _ _ _ fun _ =>
        packLeavesToWords64_callsOk $targ _ _ _ fun _ =>
          packLeavesToWords64_callsOk $targ _ _ _ fun _ =>
            words2ToDwords4_callsOk fun _ _ _ _ =>
              words2ToDwords4_callsOk fun _ _ _ _ =>
                $lem fun _ _ _ _ =>
                  dwords4ToWords2_callsOk fun _ _ =>
                    unpackWords64ToLeaves_callsOk $targ _ 0 _ _ fun _ =>
                      packLeavesToLegal_callsOk $targ _ _ _ fun _ => $hk _))

/-- `legalOp` introduces no `.call` or `.exit` instructions outside continuation `k`. -/
public theorem legalOp_callsOk (target : LegalTarget) {allowed : List SigEntry} {exits : List Sym}
    {outRs rs' : List Ty} (op : Op (LVar target (fun _ => Unit)) rs')
    (k : Tup (LVar target (fun _ => Unit)) rs' → Expr (fun _ => Unit) (fun _ => Unit) outRs)
    (hk : ∀ res, (k res).callsOk allowed exits) :
    (legalOp target op k).callsOk allowed exits := by
  rcases op with ⟨code, args⟩
  cases code with
  | copy => exact hk _
  | add t | sub t | mul t =>
    dsimp only [legalOp]
    refine legalBinTree_callsOk target _ _ _ ?_ ?_ ?_ t _ _ none _ fun _ => hk _
    · intro _ _ _ h; dsimp only [Expr.callsOk]; exact h _
    · intro n _ _ _ h; exact legalBitsArith_callsOk target n _ _ _ _ h
    · intro f _ _ _ h; exact legalFloatBits2_callsOk _ f _ _ _ h
  | neg t =>
    dsimp only [legalOp]
    refine legalUnaryTree_callsOk target _ _ ?_ ?_ ?_ t _ _ fun _ => hk _
    · intro _ _ h; exact h _
    · intro n _ _ h; split
      · exact h _
      · try dsimp only [Expr.callsOk]
        exact emitMaskToN_callsOk h
    · intro f _ _ h; exact legalFloatBits1_callsOk _ f _ _ h
  | and t | or t | xor t =>
    dsimp only [legalOp]
    refine legalBinTree_callsOk target _ _ _ ?_ ?_ ?_ t _ _ none _ fun _ => hk _
    · intro _ _ _ h; dsimp only [Expr.callsOk]; exact h _
    · intro n _ _ _ h; exact legalBitsArith_callsOk target n _ _ _ _ h
    · intro f _ _ _ h; exact legalFloatBit2_callsOk target _ _ f _ _ _ h
  | not t =>
    dsimp only [legalOp]
    refine legalUnaryTree_callsOk target _ _ ?_ ?_ ?_ t _ _ fun _ => hk _
    · intro _ _ h; dsimp only [Expr.callsOk]; exact h _
    · intro n _ _ h; split
      · exact h _
      · split
        · try dsimp only [Expr.callsOk]
          exact h _
        · try dsimp only [Expr.callsOk]
          exact emitMaskToN_callsOk h
    · intro f _ _ h; split
      · dsimp only [Expr.callsOk]; exact h _
      · try dsimp only [Expr.callsOk]
        exact h _
  | declassify t =>
    dsimp only [legalOp]
    refine legalUnaryTree_callsOk target _ _ ?_ ?_ ?_ t _ _ fun _ => hk _
    · intro _ _ h; dsimp only [Expr.callsOk]; exact h _
    · intro _ _ _ h; dsimp only [Expr.callsOk]; exact h _
    · intro _ _ _ h; dsimp only [Expr.callsOk]; exact h _
  | ternlog t imm =>
    dsimp only [legalOp]
    refine legalTernaryTree_callsOk target _ _ ?_ ?_ ?_ t _ _ _ _ fun _ => hk _
    · intro _ _ _ _ h; exact emitTernlogBool_callsOk h
    · intro n _ _ _ _ h; split
      · exact h _
      · split
        · try dsimp only [Expr.callsOk]
          exact emitMaskToN_callsOk h
        · exact emitTernlogBits_callsOk fun _ => emitMaskToN_callsOk h
    · intro f _ _ _ _ h; split
      · dsimp only [Expr.callsOk]; exact h _
      · try dsimp only [Expr.callsOk]; split
        · try dsimp only [Expr.callsOk]
          exact h _
        · exact emitTernlogBits_callsOk fun _ => by dsimp only [Expr.callsOk]; exact h _
  | shl t | lshr t | ashr t | rotl t | rotr t =>
    dsimp only [legalOp]
    refine legalBinTree_callsOk target _ _ _ ?_ ?_ ?_ t _ _ (some _) _ fun _ => hk _
    · intro _ _ _ h; exact h _
    · intro n _ _ _ h; exact legalBitsArith_callsOk target n _ _ _ _ h
    · intro f _ _ _ h; exact legalFloatBits2_callsOk _ f _ _ _ h
  | fshl n | fshr n =>
    dsimp only [legalOp]; solve_op_cps hk
  | bswap t =>
    dsimp only [legalOp]
    exact legalBswapTree_callsOk target t _ _ fun _ => hk _
  | clz n | cls n | rbit n | ctz n | popcnt n =>
    dsimp only [legalOp]; solve_op_cps hk
  | udiv n | urem n | sdiv n | srem n | udiv0 n | sdiv0 n | urem0 n | srem0 n =>
    dsimp only [legalOp, legalOpUDiv0Rem0, legalOpSDiv0Rem0]; solve_op_cps hk
  | addc n | subb n | umulw n | smulw n =>
    dsimp only [legalOp]; solve_op_cps hk
  | fneg _ | fabs _ | fsqrt _ =>
    dsimp only [legalOp]
    refine legalUnaryTree_callsOk target _ _ ?_ ?_ ?_ _ _ _ fun _ => hk _
    · intro _ _ h; exact h _
    · intro _ _ _ h; exact h _
    · intro _ _ _ h; try dsimp only [Expr.callsOk]; exact h _
  | fadd _ | fsub _ | fmul _ | fdiv _ =>
    dsimp only [legalOp]
    refine legalBinTree_callsOk target _ _ _ ?_ ?_ ?_ _ _ _ none _ fun _ => hk _
    · intro _ _ _ h; exact h _
    · intro _ _ _ _ h; exact h _
    · intro _ _ _ _ h; try dsimp only [Expr.callsOk]; exact h _
  | ffma _ =>
    dsimp only [legalOp]
    refine legalTernaryTree_callsOk target _ _ ?_ ?_ ?_ _ _ _ _ _ fun _ => hk _
    · intro _ _ _ _ h; exact h _
    · intro _ _ _ _ _ h; exact h _
    · intro _ _ _ _ _ h; try dsimp only [Expr.callsOk]; exact h _
  | cmp o t =>
    dsimp only [legalOp]
    exact legalCmpTree_callsOk target o t _ _ _ fun _ => hk _
  | fcmp o t =>
    dsimp only [legalOp]
    exact legalFCmpTree_callsOk target o t _ _ _ fun _ => hk _
  | select t =>
    dsimp only [legalOp]
    exact legalSelectTree_callsOk target _ t _ _ _ fun _ => hk _
  | blend t =>
    dsimp only [legalOp]
    exact legalBlendTree_callsOk target t _ _ _ _ fun _ => hk _
  | zext m n =>
    dsimp only [legalOp]
    rcases legalArg target args.fst with ⟨a', ⟨⟩⟩
    exact callsOk_ite (fun _ => legalTruncBits_callsOk target m n _ _ hk)
      (fun _ => legalZextBits_callsOk target m n _ _ hk)
  | sext m n =>
    dsimp only [legalOp]
    rcases legalArg target args.fst with ⟨a', ⟨⟩⟩
    refine callsOk_ite (fun _ => legalTruncBits_callsOk target m n _ _ hk) (fun _ => ?_)
    solve_op_cps hk
  | trunc m n =>
    dsimp only [legalOp]
    rcases legalArg target args.fst with ⟨a', ⟨⟩⟩
    exact callsOk_ite (fun _ => legalZextBits_callsOk target m n _ _ hk)
      (fun _ => legalTruncBits_callsOk target m n _ _ hk)
  | ofBool n =>
    dsimp only [legalOp]; solve_op_cps hk
  | fptoui _ _ | fptosi _ _ | uitofp _ _ | sitofp _ _ | fcvt _ _ =>
    dsimp only [legalOp]; solve_op_cps hk
  | bitcast s d _ =>
    dsimp only [legalOp]
    have hslow : ∀ la,
        (splitLegalToLeaves target s la fun fx =>
          packLeavesToWords64 target s fx fun words =>
            unpackWords64ToLeaves target words 0 d fun fu =>
              packLeavesToLegal target d fu fun res => k (res, ())).callsOk allowed exits :=
      fun _ =>
        splitLegalToLeaves_callsOk target s _ _ fun _ =>
          packLeavesToWords64_callsOk target s _ _ fun _ =>
            unpackWords64ToLeaves_callsOk target _ 0 d _ fun _ =>
              packLeavesToLegal_callsOk target d _ _ fun _ => hk _
    repeat' (first
      | exact hslow _
      | exact hk _
      | (dsimp only [Expr.callsOk]; exact hk _)
      | split)
  | mkpair a b =>
    dsimp only [legalOp]
    refine callsOk_dite (fun _ => ?_) (fun _ => hk _)
    exact packFromLegal_callsOk target a _ _ fun _ =>
      packFromLegal_callsOk target b _ _ fun _ => by dsimp only [Expr.callsOk]; exact hk _
  | unpair a b =>
    dsimp only [legalOp]
    refine callsOk_dite (fun hkp => ?_) (fun _ => hk _)
    cases (packedToTup hkp (legalArg target args.fst)).fst with
    | imm _ => exact hk _
    | var _ =>
      dsimp only [Expr.callsOk]
      exact unpackToLegal_callsOk target a _ _ fun _ =>
        unpackToLegal_callsOk target b _ _ fun _ => hk _
  | shufd t imm =>
    dsimp only [legalOp]
    exact legalShufd_callsOk target imm t _ _ fun _ => hk _
  | blendw t imm =>
    dsimp only [legalOp]
    exact legalBlendw_callsOk target imm t _ _ _ fun _ => hk _
  | alignr t imm =>
    dsimp only [legalOp]
    exact legalAlignr_callsOk target imm t _ _ _ fun _ => hk _
  | shufb t =>
    dsimp only [legalOp]
    exact legalShufb_callsOk target t _ _ _ fun _ => hk _
  | sha256rnds2 =>
    dsimp only [legalOp]
    refine callsOk_dite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
    exact splitLegalToLeaves_callsOk target _ _ _ fun _ =>
        splitLegalToLeaves_callsOk target _ _ _ fun _ =>
          splitLegalToLeaves_callsOk target _ _ _ fun _ =>
            packLeavesToWords64_callsOk target _ _ _ fun _ =>
              packLeavesToWords64_callsOk target _ _ _ fun _ =>
                packLeavesToWords64_callsOk target _ _ _ fun _ =>
                  words2ToDwords4_callsOk fun _ _ _ _ =>
                    words2ToDwords4_callsOk fun _ _ _ _ =>
                      words2ToDwords4_callsOk fun _ _ _ _ =>
                        scalarSha256rnds2_callsOk fun _ _ _ _ =>
                          dwords4ToWords2_callsOk fun _ _ =>
                            unpackWords64ToLeaves_callsOk target _ 0 _ _ fun _ =>
                              packLeavesToLegal_callsOk target _ _ _ fun _ => hk _
  | sha256msg1 => solve_sha_legal target scalarSha256msg1_callsOk hk
  | sha256msg2 => solve_sha_legal target scalarSha256msg2_callsOk hk
  | prefetch _ =>
    dsimp only [legalOp, legalOpPrefetch]
    refine callsOk_dite (fun _ => by dsimp only [Expr.callsOk]; exact hk ()) (fun _ => hk ())
  | pcmpMask o t =>
    dsimp only [legalOp, legalOpPcmpMask]
    refine legalBinTree_callsOk target _ _ _ ?_ ?_ ?_ t _ _ none _ fun _ => hk _
    · intro _ _ _ h; exact h _
    · intro n _ _ _ h; dsimp only [legalPcmpMaskBits]; solve_op_cps h
    · intro _ _ _ _ h; exact h _
  | vmovemask t =>
    dsimp only [legalOp, legalOpVmovemask]
    refine callsOk_dite (fun _ => ?_) (fun _ => hk _)
    exact callsOk_ite (fun _ => legalCollectMsbs_callsOk target _ t _ _ fun _ => hk _)
      (fun _ => hk _)
  | splat s v =>
    dsimp only [legalOp, legalOpSplat]
    exact legalSplat_callsOk target s _ v _ fun _ => hk _
  | extractLane v e i =>
    dsimp only [legalOp, legalOpExtractLane]
    exact legalExtractLane_callsOk target e v i _ _ fun _ => hk _
  | insertLane v e i =>
    dsimp only [legalOp, legalOpInsertLane]
    exact legalInsertLane_callsOk target e _ v i _ _ fun _ => hk _
  | perm128 t imm =>
    dsimp only [legalOp, legalOpPerm128]
    cases t with
    | bool | bits _ | float _ => exact hk _
    | pair a b =>
      dsimp only [legalPerm128]
      refine callsOk_dite (fun _ => ?_) (fun _ => hk _)
      refine callsOk_dite (fun _ => ?_) (fun _ => hk _)
      refine callsOk_dite (fun _ => ?_) (fun _ => ?_)
      · refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
        exact splitLegalPair_callsOk target a b _ _ fun _ _ =>
          splitLegalPair_callsOk target a b _ _ fun _ _ =>
            combineLegalPair_callsOk target a b _ _ _ fun _ => hk _
      · exact splitLegalPair_callsOk target a b _ _ fun _ _ =>
          splitLegalPair_callsOk target a b _ _ fun _ _ =>
            combineLegalPair_callsOk target a b _ _ _ fun _ => hk _
  | permd idxTy t =>
    dsimp only [legalOp, legalOpPermd]
    refine callsOk_dite (fun _ => ?_) (fun _ => hk _)
    refine callsOk_dite (fun _ => ?_) (fun _ => hk _)
    refine callsOk_dite (fun _ => ?_) (fun _ => ?_)
    · refine callsOk_ite (fun _ => by dsimp only [Expr.callsOk]; exact hk _) (fun _ => ?_)
      refine splitLegalToLeaves_callsOk target v8i32 _ _ fun fi =>
        splitLegalToLeaves_callsOk target v8i32 _ _ fun fs => ?_
      rcases fi with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩
      rcases fs with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩
      dsimp only [scalarPermdOne, Expr.callsOk]
      exact packLeavesToLegal_callsOk target v8i32 _ _ fun _ => hk _
    · refine splitLegalToLeaves_callsOk target v8i32 _ _ fun fi =>
        splitLegalToLeaves_callsOk target v8i32 _ _ fun fs => ?_
      rcases fi with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩
      rcases fs with ⟨_, _, _, _, _, _, _, _, ⟨⟩⟩
      dsimp only [scalarPermdOne, Expr.callsOk]
      exact packLeavesToLegal_callsOk target v8i32 _ _ fun _ => hk _

end LegalCallsHelpers

/-- `legalLoad` introduces no `.call` or `.exit` instructions outside continuation `k`. -/
public theorem legalLoad_callsOk (target : LegalTarget) {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} :
    ∀ (t : Ty) (ptr : Arg (fun _ => Unit) i64)
      (k : LVar target (fun _ => Unit) t → Expr (fun _ => Unit) (fun _ => Unit) rs),
      (∀ res, (k res).callsOk allowed exits) →
      (legalLoad target t ptr k).callsOk allowed exits
  | .bool, _, k, hk => hk _
  | .bits n, ptr, k, hk => by
    dsimp only [legalLoad]; split
    · exact hk _
    · exact emitLoadBits_callsOk target.bitWidths n _ ptr _ fun r => hk (r, ())
  | .float _, _, k, hk => hk _
  | .pair a b, ptr, k, hk => by
    dsimp only [legalLoad]
    split
    · exact hk _
    · split
      · refine legalLoad_callsOk target a ptr _ fun _ => ?_
        try dsimp only
        split
        · exact legalLoad_callsOk target b ptr _ fun _ => hk _
        · dsimp only [Expr.callsOk]
          exact legalLoad_callsOk target b _ _ fun _ => hk _
      · split
        · exact unpackWords64ToLeaves_callsOk target [] 0 (.pair a b) _ fun _ =>
            packLeavesToLegal_callsOk target (.pair a b) _ k hk
        · exact loadByteChunksToWords64_callsOk ptr 0 _ [] (.imm 0#64) 0 _ fun _ =>
            unpackWords64ToLeaves_callsOk target _ 0 (.pair a b) _ fun _ =>
              packLeavesToLegal_callsOk target (.pair a b) _ k hk

/-- `legalStore` introduces no `.call` or `.exit` instructions outside continuation `k`. -/
public theorem legalStore_callsOk (target : LegalTarget) {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    ∀ (t : Ty) (v : LVar target (fun _ => Unit) t) (ptr : Arg (fun _ => Unit) i64)
      (k : Expr (fun _ => Unit) (fun _ => Unit) rs),
      k.callsOk allowed exits →
      (legalStore target t v ptr k).callsOk allowed exits
  | .bool, (_, ()), _, k, hk => hk
  | .bits n, (_, ()), ptr, k, hk => by
    dsimp only [legalStore]; split
    · exact hk
    · exact emitStoreBits_callsOk target.bitWidths n _ _ ptr k hk
  | .float _, (_, ()), _, k, hk => hk
  | .pair a b, xs, ptr, k, hk => by
    dsimp only [legalStore]
    split
    · exact hk
    · split
      · refine legalStore_callsOk target a _ ptr _ ?_
        split
        · exact legalStore_callsOk target b _ ptr k hk
        · exact legalStore_callsOk target b _ _ k hk
      · split
        · exact hk
        · exact splitLegalToLeaves_callsOk target (.pair a b) xs _ fun _ =>
            packLeavesToWords64_callsOk target (.pair a b) _ _ fun _ =>
              storeByteChunksFromWords64_callsOk _ ptr 0 _ k hk

private theorem tup_units_gen_eq {α : Type} :
    ∀ {ts : List α} (xs : Tup (fun _ => Unit) ts), xs = Tup.units ts
  | [], () => rfl
  | _ :: _, ((), rest) => congrArg ((), ·) (tup_units_gen_eq rest)

private theorem legalBlocks_callsOk_aux (target : LegalTarget) {allowed : List SigEntry}
    {exits : List Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)}
      (b : Blocks (LVar target (fun _ => Unit)) (LLab target (fun _ => Unit)) rs sig),
      (∀ {ts} (i : Member ts sig) (ys : Tup (fun _ => Unit) (target.legalSig ts)),
        (legalExpr target (b.get i (splitParams target ts ys))).callsOk
          (allowed.map (sigEntryLegal target)) exits) →
      (legalBlocks target b).callsOk (allowed.map (sigEntryLegal target)) exits
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => by
    dsimp only [legalBlocks, Blocks.callsOk]
    exact ⟨h .here (Tup.units _), legalBlocks_callsOk_aux target _ fun i => h (.there i)⟩

/-- `legalExpr` maps every callee signature in `e` through `sigEntryLegal target` and preserves
`exits`. -/
public theorem legalExpr_callsOk (target : LegalTarget) {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty}
    {G : Ctx (LVar target (fun _ => Unit)) (fun _ => Unit)}
    {D : Ctx (LLab target (fun _ => Unit)) (fun _ => Unit)}
    {e₁ : Expr (LVar target (fun _ => Unit)) (LLab target (fun _ => Unit)) rs}
    {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}
    (hwf : Wf G D e₁ e₂) :
    e₂.callsOk allowed exits →
    (legalExpr target e₁).callsOk (allowed.map (sigEntryLegal target)) exits := by
  induction hwf using Wf.induct with
  | let_ _ _ ih =>
    intro hc
    dsimp only [legalExpr]
    exact legalOp_callsOk target _ _ fun res => ih res (Tup.units _) hc
  | roAddr _ _ ih =>
    intro hc
    dsimp only [legalExpr]
    split
    · dsimp only [Expr.callsOk]
      exact ih _ () hc
    · trivial
  | fnAddr _ _ _ =>
    intro _
    trivial
  | load t _ _ ih =>
    intro hc
    dsimp only [legalExpr]
    split
    · exact legalLoad_callsOk target t _ _ fun res => ih res () hc
    · trivial
  | store _ _ _ ih =>
    intro hc
    dsimp only [legalExpr]
    split
    · exact legalStore_callsOk target _ _ _ _ (ih hc)
    · trivial
  | call f _ _ ih =>
    intro ⟨hmem, hc⟩
    dsimp only [legalExpr, Expr.callsOk]
    exact ⟨List.mem_map.mpr ⟨(f, _, _), hmem, rfl⟩, ih _ (Tup.units _) hc⟩
  | callTable _ _ _ _ _ =>
    intro _
    trivial
  | callInd _ _ _ _ =>
    intro _
    trivial
  | stackalloc _ _ _ _ ihb ihk =>
    intro ⟨hb, hk⟩
    dsimp only [legalExpr]
    split
    · exact ⟨ihb _ () () () hb, ihk _ (Tup.units _) hk⟩
    · trivial
  | jnz _ _ _ iht ihe =>
    intro ⟨ht, he⟩
    dsimp only [legalExpr, Expr.callsOk]
    exact ⟨iht ht, ihe he⟩
  | jump _ _ => intro _; trivial
  | ret _ => intro _; trivial
  | exit f _ =>
    intro hf
    dsimp only [legalExpr, Expr.callsOk]
    exact hf
  | hlt => intro _; trivial
  | @group _ _ sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro ⟨hb, hk⟩
    dsimp only [legalExpr, Expr.callsOk]
    refine ⟨legalBlocks_callsOk_aux target _ fun i ys => ?_,
      ihk (tupLiftMap target.legalSig _ (Tup.units _)) (Tup.units _) ?_⟩
    · exact ihb (tupLiftMap target.legalSig _ (Tup.units _)) (Tup.units _) i _ (Tup.units _)
        (by rw [tup_units_gen_eq (Tup.units _)]; exact Blocks.callsOk_get hb i)
    · rw [tup_units_gen_eq (Tup.units _)] at hk
      exact hk

/-- Closed-function `callsOk` preservation for `Func.legal`. -/
public theorem Func.legal_callsOk (target : LegalTarget) {allowed : List SigEntry}
    {exits : List Sym} {as rs : List Ty} {f : Func as rs} (hf : f.Wf)
    (hc : (f (fun _ => Unit) (fun _ => Unit) (Tup.units as)).callsOk allowed exits) :
    ((Func.legal target f) (fun _ => Unit) (fun _ => Unit)
      (Tup.units (target.legalSig as))).callsOk
      (allowed.map (sigEntryLegal target)) exits := by
  exact legalExpr_callsOk target
    (hf (LVar target (fun _ => Unit)) (fun _ => Unit) (LLab target (fun _ => Unit))
      (fun _ => Unit) (splitParams target as (Tup.units _)) (Tup.units as))
    hc

end LeanQbe.T
