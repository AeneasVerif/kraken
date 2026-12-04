module

public import LeanQbe.T.Logic.Rules

/-!
# FrameCalc Standard Record-Loop Combinators (`FrameCalc.Std.Loop`)

Pure record-state `wp_while_record*` and `wp_jump_record` combinators (`0` legacy head-step
or `C0Step*` imports), shared across FrameCalc proofs, `ControlComb`, and compatibility shims.
-/

set_option autoImplicit false

namespace LeanQbe.T

public section

/-- Structured record-state loop rule for arbitrary signature `sig := [ts]`, separating pure
record invariant `Inv : α → Prop`, heap predicate `MemPred : α → Mem 64 → Prop`, and caller
frame `R` from loop termination measure `μ : α → Nat`. -/
theorem wp_while_record {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat)
    (Inv : α → Prop) (MemPred : α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hentry : ∀ J : Cont ts,
      (∀ st ml, Inv st → (MemPred st ⋆ R) ml → J (proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64),
      Inv st → (MemPred st ⋆ R) ml →
      (∀ st' ml', μ st' < μ st → Inv st' → (MemPred st' ⋆ R) ml' → J (proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m := by
  refine wp_loop_group (fun n xs ml => ∃ st : α, proj st = xs ∧ μ st = n ∧ Inv st ∧
      (MemPred st ⋆ R) ml) ?_ ?_
  · intro J _ _ ml ih ⟨st, hEq, hμ, hi, hm⟩
    refine hEq ▸ hbody J st ml hi hm fun st' ml' hlt hi' hm' => ?_
    exact ih (μ st') (proj st') ml' (hμ ▸ hlt) ⟨st', rfl, rfl, hi', hm'⟩
  · intro J hJ
    exact hentry J fun st ml hi hm => hJ (μ st) (proj st) ml ⟨st, rfl, rfl, hi, hm⟩

/-- Initialized variant of `wp_while_record` taking an initial record `st₀` whose invariant and
separated heap predicate `(MemPred st₀ ⋆ R) m` hold at loop entry. -/
theorem wp_while_record_init {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (st₀ : α) (proj : α → Tup Val ts) (μ : α → Nat)
    (Inv : α → Prop) (MemPred : α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hinv₀ : Inv st₀) (hm₀ : (MemPred st₀ ⋆ R) m)
    (hentry : ∀ J : Cont ts,
      Inv st₀ → (MemPred st₀ ⋆ R) m →
      (∀ st ml, Inv st → (MemPred st ⋆ R) ml → J (proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64),
      Inv st → (MemPred st ⋆ R) ml →
      (∀ st' ml', μ st' < μ st → Inv st' → (MemPred st' ⋆ R) ml' → J (proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_record proj μ Inv MemPred R (fun J hJ => hentry J hinv₀ hm₀ hJ) hbody

/-- Single-predicate variant of `wp_while_record` when spatial and pure state are bundled into one
`Inv : α → Mem 64 → Prop`. -/
theorem wp_while_record_mem {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J (proj st) ml) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J (proj st') ml') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m := by
  refine wp_loop_group (fun n xs ml => ∃ st : α, proj st = xs ∧ μ st = n ∧ Inv st ml) ?_ ?_
  · intro J _ _ ml ih ⟨st, hEq, hμ, hi⟩
    exact hEq ▸ hbody J st ml hi fun st' ml' hlt hi' =>
      ih (μ st') (proj st') ml' (hμ ▸ hlt) ⟨st', rfl, rfl, hi'⟩
  · intro J hJ
    exact hentry J fun st ml hi => hJ (μ st) (proj st) ml ⟨st, rfl, rfl, hi⟩

/-- Pure / read-only variant of `wp_while_record` where `Mem 64` stays identically `m`. -/
theorem wp_while_record_pure {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hentry : ∀ J : Cont ts, (∀ st, Inv st → J (proj st) m) →
      wp Γ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α), Inv st →
      (∀ st', μ st' < μ st → Inv st' → J (proj st') m) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (proj st)) m) :
    wp Γ Q X (.group (sig := [ts]) bodies entry) m :=
  wp_while_record_mem proj μ (fun st ml => Inv st ∧ ml = m)
    (fun J hJ => hentry J fun st hi => hJ st m ⟨hi, rfl⟩)
    (fun J st _ ⟨hi, hm⟩ ih =>
      hm ▸ hbody J st hi fun st' hlt hi' => ih st' m hlt ⟨hi', rfl⟩)

/-- Record-state loop-with-break combinator matching `outerBodies`/`innerBodies` groups with
separated break and loop invariants sharing frame `R`. -/
theorem wp_while_record_break {Γ : Env} {rs brkTs lpTs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    {outerBodies : Tup Cont [brkTs] → Blocks Val Cont rs [brkTs]}
    {innerBodies : Tup Cont [brkTs] → Tup Cont [lpTs] → Blocks Val Cont rs [lpTs]}
    {innerEntry : Tup Cont [brkTs] → Tup Cont [lpTs] → Expr Val Cont rs}
    {β α : Type _} (projBrk : β → Tup Val brkTs)
    (BrkInv : β → Prop) (BrkMem : β → Mem 64 → Prop)
    (projLp : α → Tup Val lpTs) (μ : α → Nat)
    (Inv : α → Prop) (MemPred : α → Mem 64 → Prop) (R : Mem 64 → Prop)
    (hafter : ∀ (B : Cont brkTs) (bst : β) (ml : Mem 64),
      BrkInv bst → (BrkMem bst ⋆ R) ml →
      wp Γ Q X (Blocks.get (outerBodies (B, ())) .here (projBrk bst)) ml)
    (hbody : ∀ (B : Cont brkTs) (L : Cont lpTs) (st : α) (ml : Mem 64),
      (∀ bst ml', BrkInv bst → (BrkMem bst ⋆ R) ml' → B (projBrk bst) ml') →
      (∀ st' ml', μ st' < μ st → Inv st' → (MemPred st' ⋆ R) ml' → L (projLp st') ml') →
      Inv st → (MemPred st ⋆ R) ml →
      wp Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here (projLp st)) ml)
    (hentry : ∀ (B : Cont brkTs) (L : Cont lpTs),
      (∀ bst ml', BrkInv bst → (BrkMem bst ⋆ R) ml' → B (projBrk bst) ml') →
      (∀ st ml', Inv st → (MemPred st ⋆ R) ml' → L (projLp st) ml') →
      wp Γ Q X (innerEntry (B, ()) (L, ())) m) :
    wp Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m :=
  wp_join_group (fun xs ml => ∃ bst : β, projBrk bst = xs ∧ BrkInv bst ∧ (BrkMem bst ⋆ R) ml)
    (fun B _ ml ⟨bst, hEq, hbi, hbm⟩ => hEq ▸ hafter B bst ml hbi hbm)
    fun B hB =>
      wp_while_record projLp μ Inv MemPred R
        (fun L hL => hentry B L (fun bst _ml hbi hbm => hB _ _ ⟨bst, rfl, hbi, hbm⟩) hL)
        fun L st ml hi hm ih =>
          hbody B L st ml (fun bst _ml hbi hbm => hB _ _ ⟨bst, rfl, hbi, hbm⟩) ih hi hm

/-- Discharge a `.jump J args` obligation into a `wp_while_record` continuation hypothesis. -/
theorem wp_jump_record {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {ml : Mem 64}
    {J : Cont ts} {args : Tup (Arg Val) ts} {α : Type _} {proj : α → Tup Val ts}
    {Inv : α → Prop} {MemPred : α → Mem 64 → Prop} {R : Mem 64 → Prop}
    (st : α) (hargs : vals args = proj st) (hi : Inv st) (hm : (MemPred st ⋆ R) ml)
    (hJ : ∀ st' ml', Inv st' → (MemPred st' ⋆ R) ml' → J (proj st') ml') :
    wp Γ Q X (.jump J args) ml :=
  show J (vals args) ml from hargs ▸ hJ st ml hi hm

end

end LeanQbe.T
