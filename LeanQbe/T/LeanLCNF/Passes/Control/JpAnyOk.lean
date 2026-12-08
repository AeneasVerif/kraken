module

public import LeanQbe.T.LeanLCNF.Passes.Control.JpTrack

/-!
# Compile-Time `.ok` Invariance of `Lower1.lowerCode` Under Arbitrary `LArg`s (`JpAnyOk`)

Proves `lowerCode_sameTypes_ok`: if `(lowerCode env c₁ code).run n₁ = .ok (e₁, n₁')` and `c₂` agrees
with `c₁` on `fn`, `retTy`, `params`, `loop?.isSome`, `(vars.lookup x).map Prod.snd`, and
`(jps.lookup j).map Prod.snd`, then `∀ n₂, ∃ e₂ n₂', (lowerCode env c₂ code).run n₂ = .ok (e₂, n₂')`
— independent of concrete `argBitsWidth` values of `LArg`s in `c₂`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0 (LExpr LVar LArg LOp)
open LeanQbe.T.LeanLCNF

private theorem anyOk_dite {Q : Prop} [Decidable Q]
    {t₁ t₂ : Q → LM LExpr} {e₁ e₂ : ¬ Q → LM LExpr}
    (ht : ∀ h : Q, LMAnyOk (t₁ h) (t₂ h)) (he : ∀ h : ¬ Q, LMAnyOk (e₁ h) (e₂ h)) :
    LMAnyOk (if h : Q then t₁ h else e₁ h) (if h : Q then t₂ h else e₂ h) := by
  by_cases h : Q <;> simp only [h, ↓reduceDIte]
  · exact ht h
  · exact he h

private theorem natBin_cat (rt : LArg) (op : String) (resW : Nat) (a b : LArg)
    {fast : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ lbl (slow : LM LExpr), LMTotal slow →
      LMTotal (fast slow (fun r => .jump lbl [.bits resW] [r]))) :
    CAT1 (natBin rt op resW a b fast) := by
  conv => arg 1; ext k; unfold natBin
  exact tagBin_cat rt "lcnf_nat_slow" (natOpCode op) resW a b hfast

private theorem natPred_cat (rt a : LArg) :
    CAT1 (fun k => isScalarObj a fun s => withJoin1 i64 k fun j => do
      let slow ← rtCall1 rt "lcnf_nat_slow" [imm64 (natOpCode "pred"), a, imm64 1] 64
        fun r => pure (j r)
      let fast ← cmpOp .eq 64 a (imm64 1) fun z => do
        let sub ← sub64 a (imm64 2) fun r => pure (j r)
        pure (.jnz z (j (imm64 1)) sub)
      pure (.jnz s fast slow)) :=
  CAT1.bind (isScalarObj_cat a) fun s =>
    withJoin1_cat i64 fun lbl =>
      LMTotal.bind_expr
        (rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
        LMTotal.bind_expr
          (op1_total .bool _ _ fun z =>
            LMTotal.bind_expr
              (op1_total i64 _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun esub =>
              LMTotal.pure (.jnz z (.jump lbl [i64] [imm64 1]) esub)) fun ef =>
          LMTotal.pure (.jnz s ef es)

private theorem natDivMod_cat (rt : LArg) (op : String) (code : OpCode [i64, i64] [i64])
    (a b zVal : LArg) :
    CAT1 (natBin rt op 64 a b (fun _ j =>
      lshr64 b (imm64 1) fun y => cmpOp .eq 64 y (imm64 0) fun z => do
        let e ← lshr64 a (imm64 1) fun x =>
          LeanLCNF.op1 i64 code [x, y] fun q => boxSmall q fun r => pure (j r)
        pure (.jnz z (j zVal) e))) :=
  natBin_cat rt op 64 a b fun lbl _ _ =>
    op1_total i64 _ _ fun _ => op1_total .bool _ _ fun z =>
      LMTotal.bind_expr (op1_total i64 _ _ fun _ => op1_total i64 _ _ fun q =>
        boxSmall_total q fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
        LMTotal.pure (.jnz z (.jump lbl [i64] [zVal]) ee)

private theorem natCmp_cat (rt : LArg) (op : String) (o : CmpOp) (a b : LArg) :
    CAT1 (natBin rt op 8 a b
      (fun _ j => cmpOp o 64 a b fun c => boolToU8 c fun r => pure (j r))) :=
  natBin_cat rt op 8 a b fun lbl _ _ =>
    op1_total .bool _ _ fun c => boolToU8_total c fun r => LMTotal.pure (.jump lbl [i8] [r])

theorem natPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (natPrim rt₁ op as₁ k₁) (natPrim rt₂ op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (cases hlen; done)
  · unfold natPrim natPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _
  · unfold natPrim natPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals
      subst heq
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2, natBin]
      try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (natPred_cat rt₁ a₁) (natPred_cat rt₂ a₂) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold natPrim natPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals
      subst heq
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2, natBin]
      try exact LMAnyOk.lfail _ _
    · -- add
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "add") 64 a b
          fun slow j => sub64 a (imm64 1) fun s => add64 s b fun r =>
            cmpOp .ult 64 r b fun ovf => do pure (.jnz ovf (← slow) (j r))) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ hsl =>
          op1_total i64 _ _ fun _ => op1_total i64 _ _ fun r => op1_total .bool _ _ fun ovf =>
            LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz ovf es (.jump lbl [i64] [r]))
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · -- sub
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "sub") 64 a b
          fun _ j => cmpOp .ult 64 a b fun lt => do
            let e ← sub64 a b fun d => add64 d (imm64 1) fun r => pure (j r)
            pure (.jnz lt (j (imm64 1)) e)) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ _ =>
          op1_total .bool _ _ fun lt =>
            LMTotal.bind_expr (op1_total i64 _ _ fun _ => op1_total i64 _ _ fun r =>
              LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
              LMTotal.pure (.jnz lt (.jump lbl [i64] [imm64 1]) ee)
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · -- mul
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "mul") 64 a b
          fun slow j => lshr64 a (imm64 1) fun x => lshr64 b (imm64 1) fun y =>
            LeanLCNF.op2 i64 i64 (.umulw 64) [x, y] fun lo hi =>
            lshr64 lo (imm64 63) fun top => or64 hi top fun bad =>
            cmpOp .ne 64 bad (imm64 0) fun ovf => do
              let e ← boxSmall lo fun r => pure (j r)
              pure (.jnz ovf (← slow) e)) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ hsl =>
          op1_total i64 _ _ fun _ => op1_total i64 _ _ fun _ =>
          op2_total i64 i64 (.umulw 64) _ fun lo _ =>
          op1_total i64 _ _ fun _ => op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ovf =>
            LMTotal.bind_expr
              (boxSmall_total lo fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
            LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz ovf es ee)
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · exact CAT1.toAnyOk (natDivMod_cat rt₁ _ (.udiv 64) a₁ b₁ (imm64 1))
        (natDivMod_cat rt₂ _ (.udiv 64) a₂ b₂ (imm64 1)) hk
    · exact CAT1.toAnyOk (natDivMod_cat rt₁ _ (.urem 64) a₁ b₁ a₁)
        (natDivMod_cat rt₂ _ (.urem 64) a₂ b₂ a₂) hk
    · exact CAT1.toAnyOk (natCmp_cat rt₁ "decEq" .eq a₁ b₁) (natCmp_cat rt₂ "decEq" .eq a₂ b₂) hk
    · exact CAT1.toAnyOk (natCmp_cat rt₁ "decEq" .eq a₁ b₁) (natCmp_cat rt₂ "decEq" .eq a₂ b₂) hk
    · exact CAT1.toAnyOk (natCmp_cat rt₁ "decLt" .ult a₁ b₁) (natCmp_cat rt₂ "decLt" .ult a₂ b₂) hk
    · exact CAT1.toAnyOk (natCmp_cat rt₁ "decLt" .ult a₁ b₁) (natCmp_cat rt₂ "decLt" .ult a₂ b₂) hk
    · exact CAT1.toAnyOk (natCmp_cat rt₁ "decLe" .ule a₁ b₁) (natCmp_cat rt₂ "decLe" .ule a₂ b₂) hk
    · exact CAT1.toAnyOk (natCmp_cat rt₁ "decLe" .ule a₁ b₁) (natCmp_cat rt₂ "decLe" .ule a₂ b₂) hk
    · -- shiftRight
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "shiftRight") 64 a b
          fun _ j => lshr64 b (imm64 1) fun y => cmpOp .ult 64 y (imm64 63) fun ok => do
            let e ← add64 y (imm64 1) fun y1 => lshr64 a y1 fun x =>
              boxSmall x fun r => pure (j r)
            pure (.jnz ok e (j (imm64 1)))) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ _ =>
          op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok =>
            LMTotal.bind_expr (op1_total i64 _ _ fun _ => op1_total i64 _ _ fun x =>
              boxSmall_total x fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
              LMTotal.pure (.jnz ok ee (.jump lbl [i64] [imm64 1]))
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · -- land
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "land") 64 a b
          (fun _ j => and64 a b fun r => pure (j r))) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ _ =>
          op1_total i64 (.and i64) [a, b] fun r => LMTotal.pure (.jump lbl [i64] [r])
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · -- lor
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "lor") 64 a b
          (fun _ j => or64 a b fun r => pure (j r))) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ _ =>
          op1_total i64 (.or i64) [a, b] fun r => LMTotal.pure (.jump lbl [i64] [r])
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · -- xor
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "xor") 64 a b
          (fun _ j => LeanLCNF.op1 i64 (.xor i64) [a, b] fun x =>
            or64 x (imm64 1) fun r => pure (j r))) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ _ =>
          op1_total i64 (.xor i64) [a, b] fun x =>
            op1_total i64 (.or i64) [x, imm64 1] fun r => LMTotal.pure (.jump lbl [i64] [r])
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · -- shiftLeft
      have hc (rt a b : LArg) : CAT1 (tagBin rt "lcnf_nat_slow" (natOpCode "shiftLeft") 64 a b
          fun slow j => lshr64 b (imm64 1) fun y => cmpOp .ult 64 y (imm64 63) fun ok => do
            let sh ← lshr64 a (imm64 1) fun x => shl64 x y fun z =>
              lshr64 z y fun x' => cmpOp .eq 64 x' x fun ok1 =>
              lshr64 z (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok2 => do
                let boxed ← boxSmall z fun r => pure (j r)
                pure (.jnz ok1 (.jnz ok2 boxed (← slow)) (← slow))
            pure (.jnz ok sh (← slow))) :=
        tagBin_cat rt _ _ 64 a b fun lbl _ hsl =>
          op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok =>
            LMTotal.bind_expr
              (op1_total i64 _ _ fun _ => op1_total i64 _ _ fun z =>
               op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok1 =>
               op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok2 =>
               LMTotal.bind_expr
                 (boxSmall_total z fun r => LMTotal.pure (.jump lbl [i64] [r])) fun eb =>
               LMTotal.bind_expr hsl fun es1 =>
               LMTotal.bind_expr hsl fun es2 =>
                 LMTotal.pure (.jnz ok1 (.jnz ok2 eb es1) es2)) fun esh =>
            LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz ok esh es)
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁ b₁) (hc rt₂ a₂ b₂) hk h
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold natPrim natPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

private theorem uintDivMod_cat (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w])
    (a b zVal : LArg) :
    CAT1 (fun k => withJoin1 (.bits w) k fun j => do
      let e ← LeanLCNF.op1 (.bits w) code [a, b] fun q => pure (j q)
      cmpOp .eq w b (imm w 0) fun z => pure (.jnz z (j zVal) e)) :=
  withJoin1_cat (.bits w) fun lbl =>
    LMTotal.bind_expr
      (op1_total (.bits w) code [a, b] fun q => LMTotal.pure (.jump lbl [.bits w] [q])) fun ee =>
      op1_total .bool (.cmp .eq (.bits w)) [b, imm w 0] fun z =>
        LMTotal.pure (.jnz z (.jump lbl [.bits w] [zVal]) ee)

private theorem uintCmp_cat (o : CmpOp) (w : Nat) (a b : LArg) :
    CAT1 (fun k => cmpOp o w a b fun c => boolToU8 c k) :=
  CAT1.bind (op1_cat .bool (.cmp o (.bits w)) [a, b]) boolToU8_cat

private theorem uintShift_cat (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w]) (a b : LArg) :
    CAT1 (fun k => LeanLCNF.op1 (.bits w) (.and (.bits w)) [b, imm w (w - 1)]
      fun s => LeanLCNF.op1 (.bits w) code [a, s] k) :=
  CAT1.bind (op1_cat (.bits w) (.and (.bits w)) [b, imm w (w - 1)]) fun s =>
    op1_cat (.bits w) code [a, s]

theorem uintPrim_anyOk (rt₁ rt₂ : LArg) (w : Nat) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (uintPrim rt₁ w op as₁ k₁) (uintPrim rt₂ w op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (cases hlen; done)
  · unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _
  · unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁]) (op1_cat _ _ [a₂]) hk
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁]) (op1_cat _ _ [a₂]) hk
    · exact CAT1.toAnyOk (uintOfNat_cat rt₁ w a₁) (uintOfNat_cat rt₂ w a₂) hk
    · exact CAT1.toAnyOk (uintOfNat_cat rt₁ w a₁) (uintOfNat_cat rt₂ w a₂) hk
    · exact CAT1.toAnyOk
        (CAT1.bind0 (uintOfNat_cat rt₁ w a₁) fun _ => emitDec1_cat rt₁ a₁ .tobject true)
        (CAT1.bind0 (uintOfNat_cat rt₂ w a₂) fun _ => emitDec1_cat rt₂ a₂ .tobject true) hk
    · exact CAT1.toAnyOk (uintToNat_cat rt₁ w a₁) (uintToNat_cat rt₂ w a₂) hk
    · exact CAT1.toAnyOk (uintToNat_cat rt₁ w a₁) (uintToNat_cat rt₂ w a₂) hk
    · exact CAT1.toAnyOk
        (CAT1.bind (uintToNat_cat rt₁ w a₁) fun n => rtCall1_cat rt₁ _ [n] 64)
        (CAT1.bind (uintToNat_cat rt₂ w a₂) fun n => rtCall1_cat rt₂ _ [n] 64) hk
    · exact CAT1.toAnyOk (convW_cat w 8 a₁) (convW_cat w 8 a₂) hk
    · exact CAT1.toAnyOk (convW_cat w 16 a₁) (convW_cat w 16 a₂) hk
    · exact CAT1.toAnyOk (convW_cat w 32 a₁) (convW_cat w 32 a₂) hk
    · exact CAT1.toAnyOk (convW_cat w 64 a₁) (convW_cat w 64 a₂) hk
    · exact CAT1.toAnyOk (convW_cat w 64 a₁) (convW_cat w 64 a₂) hk
    · exact CAT1.toAnyOk
        (CAT1.bind (convW_cat w 64 a₁) fun x => rtCall1_cat rt₁ _ [imm64 15, x] 64)
        (CAT1.bind (convW_cat w 64 a₂) fun x => rtCall1_cat rt₂ _ [imm64 15, x] 64) hk
  · unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁, b₁]) (op1_cat _ _ [a₂, b₂]) hk
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁, b₁]) (op1_cat _ _ [a₂, b₂]) hk
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁, b₁]) (op1_cat _ _ [a₂, b₂]) hk
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁, b₁]) (op1_cat _ _ [a₂, b₂]) hk
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁, b₁]) (op1_cat _ _ [a₂, b₂]) hk
    · exact CAT1.toAnyOk (op1_cat _ _ [a₁, b₁]) (op1_cat _ _ [a₂, b₂]) hk
    · exact CAT1.toAnyOk (uintShift_cat w (.shl _) a₁ b₁) (uintShift_cat w (.shl _) a₂ b₂) hk
    · exact CAT1.toAnyOk (uintShift_cat w (.lshr _) a₁ b₁) (uintShift_cat w (.lshr _) a₂ b₂) hk
    · exact CAT1.toAnyOk (uintDivMod_cat w (.udiv w) a₁ b₁ (imm w 0))
        (uintDivMod_cat w (.udiv w) a₂ b₂ (imm w 0)) hk
    · exact CAT1.toAnyOk (uintDivMod_cat w (.urem w) a₁ b₁ a₁)
        (uintDivMod_cat w (.urem w) a₂ b₂ a₂) hk
    · exact CAT1.toAnyOk (uintCmp_cat .eq w a₁ b₁) (uintCmp_cat .eq w a₂ b₂) hk
    · exact CAT1.toAnyOk (uintCmp_cat .eq w a₁ b₁) (uintCmp_cat .eq w a₂ b₂) hk
    · exact CAT1.toAnyOk (uintCmp_cat .ult w a₁ b₁) (uintCmp_cat .ult w a₂ b₂) hk
    · exact CAT1.toAnyOk (uintCmp_cat .ult w a₁ b₁) (uintCmp_cat .ult w a₂ b₂) hk
    · exact CAT1.toAnyOk (uintCmp_cat .ule w a₁ b₁) (uintCmp_cat .ule w a₂ b₂) hk
    · exact CAT1.toAnyOk (uintCmp_cat .ule w a₁ b₁) (uintCmp_cat .ule w a₂ b₂) hk
    · exact CAT1.toAnyOk (uintOfNat_cat rt₁ w a₁) (uintOfNat_cat rt₂ w a₂) hk
  · unfold uintPrim uintPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

theorem arrayPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (arrayPrim rt₁ op as₁ k₁) (arrayPrim rt₂ op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | ⟨d₁, _ | ⟨e₁, _ | ⟨f₁, _ | _⟩⟩⟩⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | ⟨d₂, _ | ⟨e₂, _ | ⟨f₂, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (cases hlen; done)
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 b₁ 8) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 b₂ 8) boxSmall_cat) hk
    · exact CAT1.toAnyOk (loadAt_cat i64 b₁ 8) (loadAt_cat i64 b₂ 8) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact hk d₁ d₂
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold arrayPrim arrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

local macro "peel_anyOk" : tactic => `(tactic| (
  all_goals repeat (refine anyOk_dite (fun _ => ?_) (fun _ => ?_); rotate_left)
  all_goals (try subst ‹_ = _›; try dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2])
  all_goals repeat (refine anyOk_dite (fun _ => ?_) (fun _ => ?_); rotate_left)
  all_goals (try subst ‹_ = _›; try dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2])
  all_goals repeat (refine anyOk_dite (fun _ => ?_) (fun _ => ?_); rotate_left)
  all_goals (try subst ‹_ = _›; try dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2])
  all_goals try exact LMAnyOk.lfail _ _))

theorem stringPrim_anyOk (rt₁ rt₂ : LArg) (parts : List String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (stringPrim rt₁ parts as₁ k₁) (stringPrim rt₂ parts as₂ k₂) := by
  rcases as₁ with _ | ⟨s₁, _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨s₂, _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩⟩ <;>
    try (cases hlen; done)
  · dsimp only [stringPrim]; exact LMAnyOk.lfail _ _
  · unfold stringPrim stringPrim.match_1
    rcases parts with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;>
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
    peel_anyOk
    · exact CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 s₁ 24) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 s₂ 24) boxSmall_cat) hk
    · exact CAT1.toAnyOk
        (CAT1.bind (loadAt_cat i64 s₁ 8) fun n =>
          CAT1.bind (op1_cat i64 (.sub i64) [n, imm64 1]) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 s₂ 8) fun n =>
          CAT1.bind (op1_cat i64 (.sub i64) [n, imm64 1]) boxSmall_cat) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 s₁ 24) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 s₂ 24) boxSmall_cat) hk
  · unfold stringPrim stringPrim.match_3
    rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
    peel_anyOk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact hk a₁ a₂
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold stringPrim stringPrim.match_5
    rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
      dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
    peel_anyOk
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · dsimp only [stringPrim]; exact LMAnyOk.lfail _ _

theorem byteArrayPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (byteArrayPrim rt₁ op as₁ k₁) (byteArrayPrim rt₂ op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | ⟨d₁, _ | _⟩⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | ⟨d₂, _ | _⟩⟩⟩⟩ <;>
    try (cases hlen; done)
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 a₁ 8) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 a₂ 8) boxSmall_cat) hk
    · exact CAT1.toAnyOk (loadAt_cat i64 a₁ 8) (loadAt_cat i64 a₂ 8) hk
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
    · exact hk b₁ b₂
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold byteArrayPrim byteArrayPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

theorem floatPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (floatPrim rt₁ op as₁ k₁) (floatPrim rt₂ op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | _⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
    try (cases hlen; done)
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · cases floatUnCode op with
      | none => exact LMAnyOk.lfail _ _
      | some p => exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ p.2) (rtCall1_cat rt₂ _ _ p.2) hk
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    all_goals exact hk a₁ a₂
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    cases floatBinCode op with
    | none => exact LMAnyOk.lfail _ _
    | some p => exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ p.2) (rtCall1_cat rt₂ _ _ p.2) hk
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
  · unfold floatPrim floatPrim.match_3; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

theorem charPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (charPrim rt₁ op as₁ k₁) (charPrim rt₂ op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (cases hlen; done)
  · unfold charPrim charPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _
  · unfold charPrim charPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold charPrim charPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    exact uintPrim_anyOk rt₁ rt₂ 64 "ofNat" (as₁ := [a₁]) (as₂ := [a₂]) rfl fun r₁ r₂ =>
      CAT1.toAnyOk (convW_cat 64 32 r₁) (convW_cat 64 32 r₂) hk
  · unfold charPrim charPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

private theorem intNatLike_cat (rt : LArg) (op : String) (a : LArg) :
    CAT1 (fun k => isScalarObj a fun s => withJoin1 i64 k fun j => do
      let slow : LM LExpr := intCall rt op a (imm64 1) 64 fun r => pure (j r)
      let fast ← lshr64 a (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
        pure (.jnz ok (j a) (← slow))
      pure (.jnz s fast (← slow))) :=
  CAT1.bind (isScalarObj_cat a) fun s =>
    withJoin1_cat i64 fun lbl =>
      have hsl : LMTotal (intCall rt op a (imm64 1) 64 fun r => pure (.jump lbl [i64] [r])) :=
        rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])
      LMTotal.bind_expr
        (op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok =>
          LMTotal.bind_expr hsl fun es2 =>
            LMTotal.pure (.jnz ok (.jump lbl [i64] [a]) es2)) fun ef =>
        LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz s ef es)

private theorem intAddSub_cat (rt : LArg) (op : String) (code : OpCode [i64, i64] [i64])
    (a b : LArg) :
    CAT1 (tagBin rt "lcnf_int_op" (intOpCode op) 64 a b (fun slow j =>
      LeanLCNF.op1 i64 (.ashr i64) [a, imm64 1] fun x =>
      LeanLCNF.op1 i64 (.ashr i64) [b, imm64 1] fun y =>
      LeanLCNF.op1 i64 code [x, y] fun s => intFitsSmall s fun ok => do
        let e ← boxSmall s fun r => pure (j r)
        pure (.jnz ok e (← slow)))) :=
  tagBin_cat rt "lcnf_int_op" (intOpCode op) 64 a b fun lbl _ hsl =>
    op1_total i64 _ _ fun _ => op1_total i64 _ _ fun _ => op1_total i64 code _ fun s =>
      intFitsSmall_total s fun ok =>
        LMTotal.bind_expr (boxSmall_total s fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
          LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz ok ee es)

private theorem intCmp_cat (rt : LArg) (op : String) (o : CmpOp) (a b : LArg) :
    CAT1 (tagBin rt "lcnf_int_op" (intOpCode op) 8 a b
      (fun _ j => cmpOp o 64 a b fun c => boolToU8 c fun r => pure (j r))) :=
  tagBin_cat rt "lcnf_int_op" (intOpCode op) 8 a b fun lbl _ _ =>
    op1_total .bool _ _ fun c => boolToU8_total c fun r => LMTotal.pure (.jump lbl [i8] [r])

theorem intPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (intPrim rt₁ op as₁ k₁) (intPrim rt₂ op as₂ k₂) := by
  rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | ⟨c₁, _ | _⟩⟩⟩ <;>
    rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | ⟨c₂, _ | _⟩⟩⟩ <;>
    try (cases hlen; done)
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (intNatLike_cat rt₁ _ a₁) (intNatLike_cat rt₂ _ a₂) hk
    · exact CAT1.toAnyOk (intNatLike_cat rt₁ _ a₁) (intNatLike_cat rt₂ _ a₂) hk
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (intAddSub_cat rt₁ _ (.add i64) a₁ b₁)
        (intAddSub_cat rt₂ _ (.add i64) a₂ b₂) hk
    · exact CAT1.toAnyOk (intAddSub_cat rt₁ _ (.sub i64) a₁ b₁)
        (intAddSub_cat rt₂ _ (.sub i64) a₂ b₂) hk
    · exact CAT1.toAnyOk (intCmp_cat rt₁ _ .eq a₁ b₁) (intCmp_cat rt₂ _ .eq a₂ b₂) hk
    · exact CAT1.toAnyOk (intCmp_cat rt₁ _ .slt a₁ b₁) (intCmp_cat rt₂ _ .slt a₂ b₂) hk
    · exact CAT1.toAnyOk (intCmp_cat rt₁ _ .sle a₁ b₁) (intCmp_cat rt₂ _ .sle a₂ b₂) hk
    all_goals exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
    · exact LMAnyOk.lfail _ _
    all_goals subst heq; dsimp only; try exact LMAnyOk.lfail _ _
    exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ _) (rtCall1_cat rt₂ _ _ _) hk
  · unfold intPrim intPrim.match_1; dsimp only
    repeat (refine anyOk_dite (fun h => by subst h; exact LMAnyOk.lfail _ _) (fun _ => ?_))
    exact LMAnyOk.lfail _ _

theorem int64Prim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (int64Prim rt₁ op as₁ k₁) (int64Prim rt₂ op as₂ k₂) := by
  unfold int64Prim int64Prim.match_1; dsimp only
  repeat (refine anyOk_dite (fun heq => ?_) (fun _ => ?_); rotate_left)
  · exact LMAnyOk.lfail _ _
  all_goals subst heq; dsimp only
  · rcases as₁ with _ | ⟨a₁, _ | _⟩ <;> rcases as₂ with _ | ⟨a₂, _ | _⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (uintOfNat_cat rt₁ 64 a₁) (uintOfNat_cat rt₂ 64 a₂) hk
    · exact LMAnyOk.lfail _ _
  · rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
      rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (uintCmp_cat .eq 64 a₁ b₁) (uintCmp_cat .eq 64 a₂ b₂) hk
    · exact LMAnyOk.lfail _ _
  · rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
      rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (uintCmp_cat .slt 64 a₁ b₁) (uintCmp_cat .slt 64 a₂ b₂) hk
    · exact LMAnyOk.lfail _ _
  · rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
      rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (uintCmp_cat .sle 64 a₁ b₁) (uintCmp_cat .sle 64 a₂ b₂) hk
    · exact LMAnyOk.lfail _ _
  all_goals try exact uintPrim_anyOk rt₁ rt₂ 64 _ hlen hk
  · rcases as₁ with _ | ⟨a₁, _ | _⟩ <;> rcases as₂ with _ | ⟨a₂, _ | _⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
      have hc (rt a : LArg) : CAT1 (fun k =>
          convW (argBitsWidth a) 64 a fun x => withJoin1 i64 k fun j => do
            let slow ← intCall rt "ofInt64" x (imm64 1) 64 fun r => pure (j r)
            let fast ← boxSmall x fun r => pure (j r)
            intFitsSmall x fun ok => pure (.jnz ok fast slow)) :=
        CAT1.bind (convW_cat (argBitsWidth a) 64 a) fun x =>
          withJoin1_cat i64 fun lbl =>
            LMTotal.bind_expr
              (rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
              LMTotal.bind_expr
                (boxSmall_total x fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ef =>
                intFitsSmall_total x fun ok => LMTotal.pure (.jnz ok ef es)
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ a₁) (hc rt₂ a₂) hk h
    · exact LMAnyOk.lfail _ _

private theorem objTagNat_cat (x : LArg) : CAT1 (objTagNat x) := by
  conv => arg 1; ext k; unfold objTagNat
  exact CAT1.bind (isScalarObj_cat x) fun s =>
    withJoin1_cat i64 fun lbl =>
      LMTotal.bind_expr
        (loadAt_total i8 x 7 fun t => convW_total 8 64 t fun t64 =>
          boxSmall_total t64 fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
        LMTotal.pure (.jnz s (.jump lbl [i64] [x]) ee)

theorem externPrim_anyOk (rt₁ rt₂ : LArg) (name : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (externPrim rt₁ name as₁ k₁) (externPrim rt₂ name as₂ k₂) := by
  unfold externPrim externPrim.match_5
  generalize splitDot name = sp
  rcases sp with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
    dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
  peel_anyOk
  · exact stringPrim_anyOk rt₁ rt₂ [] hlen hk
  · rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
      rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (objTagNat_cat a₁) (objTagNat_cat a₂) hk
    · exact CAT1.toAnyOk (objTagNat_cat b₁) (objTagNat_cat b₂) hk
    · exact LMAnyOk.lfail _ _
  · cases uintWidth? p0 with
    | none => exact LMAnyOk.lfail _ _
    | some w => exact uintPrim_anyOk rt₁ rt₂ w p1 hlen hk
  · exact natPrim_anyOk rt₁ rt₂ p1 hlen hk
  · exact arrayPrim_anyOk rt₁ rt₂ p1 hlen hk
  · exact stringPrim_anyOk rt₁ rt₂ [p1] hlen hk
  · exact byteArrayPrim_anyOk rt₁ rt₂ p1 hlen hk
  · exact floatPrim_anyOk rt₁ rt₂ p1 hlen hk
  · exact charPrim_anyOk rt₁ rt₂ p1 hlen hk
  · exact intPrim_anyOk rt₁ rt₂ p1 hlen hk
  · exact int64Prim_anyOk rt₁ rt₂ p1 hlen hk
  · rcases as₁ with _ | ⟨a₁, _ | _⟩ <;> rcases as₂ with _ | ⟨a₂, _ | _⟩ <;> try (cases hlen; done)
    · exact LMAnyOk.lfail _ _
    · exact CAT1.toAnyOk (rtCall1_cat rt₁ _ _ 64) (rtCall1_cat rt₂ _ _ 64) hk
    · exact LMAnyOk.lfail _ _
  · exact stringPrim_anyOk rt₁ rt₂ [p1, p2] hlen hk
  · exact hk (imm64 (2 * 64 + 1)) (imm64 (2 * 64 + 1))
  · exact stringPrim_anyOk rt₁ rt₂ _ hlen hk

/-! ## `LCtxSameTypes`, `lowerVal_anyOk`, `lowerCases_anyOk`, and `lowerCode_sameTypes_ok` -/

/-- Two `LCtx`s sharing identical function metadata and variable / join-point `LcTy` shapes. -/
@[expose] def LCtxSameTypes (c₁ c₂ : LCtx) : Prop :=
  c₁.fn = c₂.fn ∧ c₁.retTy = c₂.retTy ∧ c₁.params = c₂.params ∧
  c₁.loop?.isSome = c₂.loop?.isSome ∧
  (∀ x a₁ t, c₁.vars.lookup x = some (a₁, t) → ∃ a₂, c₂.vars.lookup x = some (a₂, t)) ∧
  (∀ j l₁ ts, c₁.jps.lookup j = some (l₁, ts) → ∃ l₂, c₂.jps.lookup j = some (l₂, ts))

theorem LCtxSameTypes.bind (x : Nat) (ty : LcTy) (r₁ r₂ : LArg) {c₁ c₂ : LCtx}
    (h : LCtxSameTypes c₁ c₂) : LCtxSameTypes (c₁.bind x r₁ ty) (c₂.bind x r₂ ty) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   fun z a₁ t hz => by
    dsimp only [LCtx.bind, List.lookup] at hz ⊢
    cases hzx : z == x
    · simp only [hzx] at hz ⊢; exact h.2.2.2.2.1 z a₁ t hz
    · simp only [hzx, Option.some.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨_, rfl⟩; exact ⟨r₂, rfl⟩,
   h.2.2.2.2.2⟩

theorem LCtxSameTypes.bindAll :
    ∀ (ps : List LcParam) {as₁ as₂ : List LArg} {c₁ c₂ : LCtx},
      as₁.length = ps.length → as₂.length = ps.length →
      LCtxSameTypes c₁ c₂ → LCtxSameTypes (c₁.bindAll ps as₁) (c₂.bindAll ps as₂)
  | [], [], [], _, _, _, _, h => h
  | p :: ps, a₁ :: as₁, a₂ :: as₂, _, _, h1, h2, h => by
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    exact LCtxSameTypes.bindAll ps (Nat.succ.inj h1) (Nat.succ.inj h2) (h.bind p.id p.ty a₁ a₂)
  | [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, h, _
  | _ :: _, [], _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _ => by cases h

private theorem cvar_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {f₁ f₂ : LArg × LcTy → LM LExpr}
    (hf : ∀ a₁ a₂ t, LMAnyOk (f₁ (a₁, t)) (f₂ (a₂, t))) :
    LMAnyOk (c₁.var x >>= f₁) (c₂.var x >>= f₂) := by
  intro n₁ e₁ n₁' h n₂
  rw [lm_bind_run] at h; rcases h with ⟨⟨a₁, t⟩, s₁, hv₁, h1⟩
  dsimp only [LCtx.var] at hv₁
  cases hlu₁ : c₁.vars.lookup x with
  | none => rw [hlu₁] at hv₁; cases hv₁
  | some p =>
    rcases p with ⟨a₁', t'⟩
    rw [hlu₁, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hv₁
    rcases hv₁ with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨a₂, hlu₂⟩ := hc.2.2.2.2.1 x a₁ t hlu₁
    obtain ⟨e₂, n₂', h2⟩ := hf a₁ a₂ t h1 n₂
    exact ⟨e₂, n₂',
      by rw [lm_bind_run]; exact ⟨(a₂, t), n₂, by dsimp [LCtx.var]; rw [hlu₂]; rfl, h2⟩⟩

private theorem argAt_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg) (t : LcTy)
    {n₁ : Nat} {r₁ : LArg} {s₁ : Nat} (h : (argAt c₁ a t).run n₁ = .ok (r₁, s₁)) :
    ∀ n₂, ∃ r₂, (argAt c₂ a t).run n₂ = .ok (r₂, n₂) := by
  cases a with
  | erased => exact fun n₂ => ⟨_, rfl⟩
  | var x =>
    dsimp only [argAt] at h; rw [lm_bind_run] at h; rcases h with ⟨⟨v₁, vt⟩, u₁, hv₁, h1⟩
    dsimp only [LCtx.var] at hv₁
    cases hlu₁ : c₁.vars.lookup x with
    | none => rw [hlu₁] at hv₁; cases hv₁
    | some p =>
      rcases p with ⟨v₁', vt'⟩
      rw [hlu₁, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hv₁
      rcases hv₁ with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨v₂, hlu₂⟩ := hc.2.2.2.2.1 x v₁ vt hlu₁
      by_cases hw : (vt.width == t.width) = true
      · exact fun n₂ => ⟨v₂, by
          dsimp only [argAt, LCtx.var]; rw [lm_bind_run]
          exact ⟨(v₂, vt), n₂, by rw [hlu₂]; rfl, by simp [hw]; rfl⟩⟩
      · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem argOwn_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg)
    {n₁ : Nat} {r₁ : LArg} {s₁ : Nat} (h : (argOwn c₁ a).run n₁ = .ok (r₁, s₁)) :
    ∀ n₂, ∃ r₂, (argOwn c₂ a).run n₂ = .ok (r₂, n₂) := by
  cases a with
  | erased => exact fun n₂ => ⟨_, rfl⟩
  | var x =>
    dsimp only [argOwn, LCtx.var] at h; rw [lm_bind_run] at h; rcases h with ⟨⟨v₁, vt⟩, _, hv₁, _⟩
    cases hlu₁ : c₁.vars.lookup x with
    | none => rw [hlu₁] at hv₁; cases hv₁
    | some p =>
      rcases p with ⟨v₁', vt'⟩
      rw [hlu₁, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hv₁
      rcases hv₁ with ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨v₂, hlu₂⟩ := hc.2.2.2.2.1 x v₁ vt hlu₁
      exact fun n₂ => ⟨v₂, by
        dsimp only [argOwn, LCtx.var]; rw [lm_bind_run]
        exact ⟨(v₂, vt), n₂, by rw [hlu₂]; rfl, rfl⟩⟩

private theorem mapM_argOwn_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) :
    ∀ (as : List LcArg) {n₁ rs₁ s₁},
      (as.mapM (argOwn c₁)).run n₁ = .ok (rs₁, s₁) →
      ∀ n₂, ∃ rs₂, (as.mapM (argOwn c₂)).run n₂ = .ok (rs₂, n₂) ∧ rs₁.length = rs₂.length
  | [], _, _, _, h => by
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact fun n₂ => ⟨[], rfl, rfl⟩
  | a :: as, _, _, _, h => by
    simp only [List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨r₁, u₁, hr₁, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl₁, v₁, htl₁, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, _⟩
    intro n₂
    obtain ⟨r₂, hr₂⟩ := argOwn_ok_pair hc a hr₁ n₂
    obtain ⟨tl₂, htl₂, hlen⟩ := mapM_argOwn_ok_pair hc as htl₁ n₂
    refine ⟨r₂ :: tl₂, ?_, congrArg (· + 1) hlen⟩
    simp only [List.mapM_cons]; rw [lm_bind_run]; refine ⟨r₂, n₂, hr₂, ?_⟩
    rw [lm_bind_run]; exact ⟨tl₂, n₂, htl₂, rfl⟩

private theorem mapM_argAt_tobj_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) :
    ∀ (as : List LcArg) {n₁ rs₁ s₁},
      (as.mapM fun a => argAt c₁ a .tobject).run n₁ = .ok (rs₁, s₁) →
      ∀ n₂, ∃ rs₂, (as.mapM fun a => argAt c₂ a .tobject).run n₂ = .ok (rs₂, n₂)
  | [], _, _, _, _ => fun _ => ⟨[], rfl⟩
  | a :: as, _, _, _, h => by
    simp only [List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨r₁, _, hr₁, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl₁, _, htl₁, _⟩
    intro n₂
    obtain ⟨r₂, hr₂⟩ := argAt_ok_pair hc a .tobject hr₁ n₂
    obtain ⟨tl₂, htl₂⟩ := mapM_argAt_tobj_ok_pair hc as htl₁ n₂
    refine ⟨r₂ :: tl₂, ?_⟩
    simp only [List.mapM_cons]; rw [lm_bind_run]; refine ⟨r₂, n₂, hr₂, ?_⟩
    rw [lm_bind_run]; exact ⟨tl₂, n₂, htl₂, rfl⟩

private theorem mapM_zip_tys_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) :
    ∀ (as : List LcArg) (ts : List LcTy) {n₁ rs₁ s₁},
      ((as.zip ts).mapM fun (a, t) => argAt c₁ a t).run n₁ = .ok (rs₁, s₁) →
      ∀ n₂, ∃ rs₂, ((as.zip ts).mapM fun (a, t) => argAt c₂ a t).run n₂ = .ok (rs₂, n₂)
  | [], _, _, _, _, _ | _ :: _, [], _, _, _, _ => fun _ => ⟨[], rfl⟩
  | a :: as, t :: ts, _, _, _, h => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨r₁, _, hr₁, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl₁, _, htl₁, _⟩
    intro n₂
    obtain ⟨r₂, hr₂⟩ := argAt_ok_pair hc a t hr₁ n₂
    obtain ⟨tl₂, htl₂⟩ := mapM_zip_tys_ok_pair hc as ts htl₁ n₂
    refine ⟨r₂ :: tl₂, ?_⟩
    simp only [List.zip_cons_cons, List.mapM_cons]; rw [lm_bind_run]; refine ⟨r₂, n₂, hr₂, ?_⟩
    rw [lm_bind_run]; exact ⟨tl₂, n₂, htl₂, rfl⟩

private theorem mapM_zip_params_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) :
    ∀ (as : List LcArg) (ps : List LcParam) {n₁ rs₁ s₁},
      ((as.zip ps).mapM fun (a, (p : LcParam)) =>
        do pure (← argAt c₁ a p.ty, p.ty.toTTy)).run n₁ = .ok (rs₁, s₁) →
      ∀ n₂, ∃ rs₂, ((as.zip ps).mapM fun (a, (p : LcParam)) =>
        do pure (← argAt c₂ a p.ty, p.ty.toTTy)).run n₂ = .ok (rs₂, n₂) ∧
        rs₁.length = rs₂.length
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by
    simp only [List.zip_nil_left, List.zip_nil_right, List.mapM_nil, lm_pure_run,
      Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact fun _ => ⟨[], rfl, rfl⟩
  | a :: as, p :: ps, _, _, _, h => by
    simp only [List.zip_cons_cons, List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨_, _, hr₁, h1⟩
    rw [lm_bind_run] at hr₁; rcases hr₁ with ⟨v₁, _, hv₁, _⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl₁, _, htl₁, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, _⟩
    intro n₂
    obtain ⟨v₂, hv₂⟩ := argAt_ok_pair hc a p.ty hv₁ n₂
    obtain ⟨tl₂, htl₂, hlen⟩ := mapM_zip_params_ok_pair hc as ps htl₁ n₂
    refine ⟨(v₂, p.ty.toTTy) :: tl₂, ?_, congrArg (· + 1) hlen⟩
    simp only [List.zip_cons_cons, List.mapM_cons]; rw [lm_bind_run]
    refine ⟨(v₂, p.ty.toTTy), n₂, ?_, ?_⟩
    · rw [lm_bind_run]; exact ⟨v₂, n₂, hv₂, rfl⟩
    · rw [lm_bind_run]; exact ⟨tl₂, n₂, htl₂, rfl⟩

private theorem spillExtras_cat (rt : LArg) :
    ∀ (i : Nat) (args : List (LArg × Ty)), CAT0 (spillExtras rt i args)
  | _, [] => by
    conv => arg 1; ext k; unfold spillExtras
    exact CAT0.id
  | i, (a, t) :: rest => by
    conv => arg 1; ext k; unfold spillExtras
    exact CAT0.comp (storeAt_cat t a rt (rtExtraOff + 8 * i)) (spillExtras_cat rt (i + 1) rest)

private theorem callFn_anyOk (rt₁ rt₂ : LArg) (sym : Sym)
    {args₁ args₂ : List (LArg × Ty)} (hlen : args₁.length = args₂.length) (ret : Ty)
    {k₁ k₂ : LArg → LM LExpr} (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (callFn rt₁ sym args₁ ret k₁) (callFn rt₂ sym args₂ ret k₂) := by
  unfold callFn; rw [← hlen]
  by_cases hgt : args₁.length > regArgs + rtExtraSlots
  · simp only [hgt, ↓reduceIte]; exact LMAnyOk.lfail _ _
  · simp only [hgt, ↓reduceIte]
    have hc (rt : LArg) (args : List (LArg × Ty)) :
        CAT1 (fun k => spillExtras rt 0 (args.drop regArgs) <|
          call1 sym (i64 :: (args.take regArgs).map (·.2)) ret
            (rt :: (args.take regArgs).map (·.1)) k) :=
      ⟨fun k n e n' h => by
        obtain ⟨m, eg, m', hg⟩ := (spillExtras_cat rt 0 (args.drop regArgs)).1 _ n e n' h
        exact (call1_cat sym _ ret _).1 k m eg m' hg,
       fun hk' => (spillExtras_cat rt 0 (args.drop regArgs)).2 ((call1_cat sym _ ret _).2 hk')⟩
    exact CAT1.toAnyOk (hc rt₁ args₁) (hc rt₂ args₂) hk

private theorem readOnceCell_cat (rt : LArg) (slot : Nat)
    {build : (LArg → LM LExpr) → LM LExpr} (hb : CPS1Total build) :
    CAT1 (readOnceCell rt slot build) := by
  conv => arg 1; ext k; unfold readOnceCell
  exact CAT1.bind (loadAt_cat i64 rt (rtGlobalsOff + 8 * slot)) fun g =>
    withJoin1_cat i64 fun lbl =>
      LMTotal.bind_expr
        (hb fun r => call0_total _ _ [rt, r]
          (storeAt_total i64 r rt _ (LMTotal.pure (.jump lbl [i64] [r])))) fun ei =>
        op1_total .bool _ [g, imm64 0] fun z => LMTotal.pure (.jnz z ei (.jump lbl [i64] [g]))

private theorem lowerReset_cat (c : LCtx) (n : Nat) (x : LArg) : CAT1 (lowerReset c n x) := by
  conv => arg 1; ext k; unfold lowerReset
  refine withJoin1_cat i64 fun lbl => ?_
  have hdec : ∀ i, LMTotal (lowerReset.decFields c n x (fun r => .jump lbl [i64] [r]) i) := by
    intro i; induction i with
    | zero => unfold lowerReset.decFields; exact LMTotal.pure _
    | succ i ih =>
      unfold lowerReset.decFields
      exact loadAt_total i64 x _ fun y => emitDec1_total c.rt y .tobject true
        (storeAt_total i64 (imm64 1) x _ ih)
  exact LMTotal.bind_expr (hdec n) fun eex =>
    LMTotal.bind_expr (emitDec1_total c.rt x .object false (LMTotal.pure _)) fun esh =>
      loadAt_total i32 x 0 fun rc => op1_total .bool _ [rc, imm 32 1] fun e =>
        LMTotal.pure (.jnz e eex esh)

private theorem lowerReuse_cat (c : LCtx) (x : LArg) (ci : LcCtor) (upd : Bool)
    (vs : List LArg) : CAT1 (lowerReuse c x ci upd vs) := by
  let hdr := ci.header
  refine ⟨fun k m e m' h => ?_, fun {k} hk => ?_⟩
  · unfold lowerReuse at h
    obtain ⟨s, m1, e1, m1', h1⟩ := (isScalarObj_cat x).1 _ m e m' h
    obtain ⟨p, m2, e2, m2', h2⟩ := (withJoin1_cat i64 fun lbl => by
      have hfr : LMTotal (allocObj c.rt ci.byteSize hdr fun p => pure (.jump lbl [i64] [p])) :=
        allocObj_total c.rt ci.byteSize hdr fun p => LMTotal.pure (.jump lbl [i64] [p])
      cases upd
      · exact LMTotal.bind_expr hfr fun ef =>
          LMTotal.bind_expr (LMTotal.pure (.jump lbl [i64] [x])) fun ek =>
            LMTotal.pure (.jnz s ef ek)
      · exact LMTotal.bind_expr hfr fun ef =>
          LMTotal.bind_expr (storeAt_total i8 _ x 7 (LMTotal.pure (.jump lbl [i64] [x]))) fun ek =>
            LMTotal.pure (.jnz s ef ek)).1 _ m1 e1 m1' h1
    obtain ⟨m3, e3, m3', h3⟩ := (storeFields_cat p 8 vs).1 (k p) m2 e2 m2' h2
    exact ⟨p, m3, e3, m3', h3⟩
  · unfold lowerReuse
    exact isScalarObj_total x fun s =>
      withJoin1_total i64 (k := fun p => storeFields p 8 vs (k p)) (fun lbl => by
        have hfr : LMTotal (allocObj c.rt ci.byteSize hdr fun p => pure (.jump lbl [i64] [p])) :=
          allocObj_total c.rt ci.byteSize hdr fun p => LMTotal.pure (.jump lbl [i64] [p])
        cases upd
        · exact LMTotal.bind_expr hfr fun ef =>
            LMTotal.bind_expr (LMTotal.pure (.jump lbl [i64] [x])) fun ek =>
              LMTotal.pure (.jnz s ef ek)
        · exact LMTotal.bind_expr hfr fun ef =>
            LMTotal.bind_expr
              (storeAt_total i8 _ x 7 (LMTotal.pure (.jump lbl [i64] [x]))) fun ek =>
              LMTotal.pure (.jnz s ef ek))
        (fun p => storeFields_total p 8 vs (hk p))

theorem lowerVal_anyOk (env : LEnv) {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂)
    (ty : LcTy) (v : LcVal) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (lowerVal env c₁ ty v k₁) (lowerVal env c₂ ty v k₂) :=
  match v with
  | .lit l =>
    match l with
    | .nat n => fun h => by
      have hnat : ∀ (cc : LCtx) kk, lowerVal env cc ty (.lit (.nat n)) kk =
          if n < 2 ^ 63 then kk (imm64 (2 * n + 1))
          else match env.bigNatLits.lookup n with
            | some slot => readBigNatLit cc.rt slot n kk
            | none => lfail s!"LeanLCNF ({cc.fn}): big Nat literal {n} has no global slot" :=
        fun _ _ => rfl
      rw [hnat] at h; rw [hnat]
      by_cases hlt : n < 2 ^ 63
      · simp only [hlt, ↓reduceIte] at h ⊢; exact hk _ _ h
      · simp only [hlt, ↓reduceIte] at h ⊢
        cases hlu : env.bigNatLits.lookup n <;> rw [hlu] at h
        · cases h
        · rename_i slot
          have hbn (rt : LArg) : CAT1 (readBigNatLit rt slot n) := by
            conv => arg 1; ext k; unfold readBigNatLit
            exact readOnceCell_cat rt slot fun hk' =>
              call1_total "lcnf_nat_alloc" [i64, i64] i64 _ fun p =>
                storeFields_total p 16 _ (hk' p)
          exact CAT1.toAnyOk (hbn c₁.rt) (hbn c₂.rt) hk h
    | .scalar _ => hk _ _
    | .str s => fun h => by
      dsimp only [lowerVal] at h ⊢
      cases hlu : env.strLits.lookup s <;> rw [hlu] at h
      · cases h
      · rename_i slot
        have hst (rt : LArg) : CAT1 (readStrLit rt slot s) := by
          conv => arg 1; ext k; unfold readStrLit
          exact readOnceCell_cat rt slot fun hk' =>
            call1_total "lcnf_str_alloc" [i64, i64, i64] i64 _ fun p =>
              storeFields_total p 32 _ (hk' p)
        exact CAT1.toAnyOk (hst c₁.rt) (hst c₂.rt) hk h
  | .erased => hk _ _
  | .ap f as =>
    cvar_anyOk hc f fun fa₁ fa₂ _ _ _ _ h n₂ => by
      rw [lm_bind_run] at h; rcases h with ⟨vs₁, _, hvs₁, h1⟩
      obtain ⟨vs₂, hvs₂, hlen⟩ := mapM_argOwn_ok_pair hc as hvs₁ n₂
      have hlen' : ((fa₁ :: vs₁).map (·, i64)).length = ((fa₂ :: vs₂).map (·, i64)).length := by
        simp [hlen]
      obtain ⟨e₂, n₂', h2⟩ := callFn_anyOk c₁.rt c₂.rt _ hlen' i64 hk h1 n₂
      exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨vs₂, n₂, hvs₂, h2⟩⟩
  | .ctor ci as => fun h => by
    have hctor : ∀ (cc : LCtx) kk, lowerVal env cc ty (.ctor ci as) kk =
        if ci.isScalar then kk (imm ty.width (if ty.isScalar then ci.cidx else 2 * ci.cidx + 1))
        else (do
          let vs ← as.mapM fun a => argAt cc a .tobject
          allocObj cc.rt ci.byteSize ci.header fun p => storeFields p 8 vs (kk p)) :=
      fun _ _ => rfl
    rw [hctor] at h; rw [hctor]
    by_cases hsc : ci.isScalar = true
    · simp only [hsc, ↓reduceIte] at h ⊢; exact hk _ _ h
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      intro n₂
      rw [lm_bind_run] at h; rcases h with ⟨vs₁, _, hvs₁, h1⟩
      obtain ⟨vs₂, hvs₂⟩ := mapM_argAt_tobj_ok_pair hc as hvs₁ n₂
      obtain ⟨e₂, n₂', h2⟩ := CAT1.toAnyOk
        (CAT1.bind0 (allocObj_cat c₁.rt ci.byteSize _) fun p => storeFields_cat p 8 vs₁)
        (CAT1.bind0 (allocObj_cat c₂.rt ci.byteSize _) fun p => storeFields_cat p 8 vs₂)
        hk h1 n₂
      exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨vs₂, n₂, hvs₂, h2⟩⟩
  | .oproj i x | .uproj i x =>
    cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (loadAt_cat i64 xa₁ (8 + 8 * i)) (loadAt_cat i64 xa₂ (8 + 8 * i)) hk
  | .sproj n off x =>
    cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (loadAt_cat ty.toTTy xa₁ (8 + 8 * n + off))
        (loadAt_cat ty.toTTy xa₂ (8 + 8 * n + off)) hk
  | .fap f as => fun h => by
    dsimp only [lowerVal, lowerFap] at h ⊢
    cases hd : env.decls.lookup f <;> rw [hd] at h
    · rw [lm_bind_run] at h; rcases h with ⟨args₁, _, ha₁, h1⟩
      intro n₂
      obtain ⟨args₂, ha₂, hlen⟩ := mapM_argOwn_ok_pair hc as ha₁ n₂
      obtain ⟨e₂, n₂', h2⟩ := externPrim_anyOk c₁.rt c₂.rt f hlen hk h1 n₂
      exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨args₂, n₂, ha₂, h2⟩⟩
    · rename_i d; dsimp only at h ⊢
      by_cases h0 : (d.params.isEmpty && !d.retTy.isScalar) = true
      · simp only [h0, ↓reduceIte] at h ⊢
        cases hg : env.globals.lookup f <;> rw [hg] at h
        · cases h
        · rename_i slot
          have hrc (rt : LArg) : CAT1 (readConst rt (mangleLc f) slot) := by
            conv => arg 1; ext k; unfold readConst
            exact readOnceCell_cat rt slot (call1_total _ [i64] i64 [rt])
          exact CAT1.toAnyOk (hrc c₁.rt) (hrc c₂.rt) hk h
      · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases har : (as.length != d.params.length) = true
        · simp only [har, ↓reduceIte] at h; cases h
        · simp only [har, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [lm_bind_run] at h; rcases h with ⟨args₁, _, ha₁, h1⟩
          intro n₂
          obtain ⟨args₂, ha₂, hlen⟩ := mapM_zip_params_ok_pair hc as d.params ha₁ n₂
          obtain ⟨e₂, n₂', h2⟩ := callFn_anyOk c₁.rt c₂.rt (mangleLc f) hlen d.retTy.toTTy
            (fun r₁ r₂ => CAT1.toAnyOk (convW_cat d.retTy.width ty.width r₁)
              (convW_cat d.retTy.width ty.width r₂) hk) h1 n₂
          exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨args₂, n₂, ha₂, h2⟩⟩
  | .pap f as => fun h => by
    have hpap : ∀ (cc : LCtx) kk, lowerVal env cc ty (.pap f as) kk = lowerPap env cc f as kk :=
      fun _ _ => rfl
    rw [hpap] at h; rw [hpap]; unfold lowerPap at h ⊢
    cases hfid : env.funIds.lookup f <;> rw [hfid] at h
    · cases h
    · rename_i fid
      cases hd : env.decls.lookup f <;> rw [hd] at h
      · cases h
      · rename_i d; dsimp only at h ⊢
        rw [lm_bind_run] at h; rcases h with ⟨vs₁, _, hvs₁, h1⟩
        intro n₂
        obtain ⟨vs₂, hvs₂, _⟩ := mapM_argOwn_ok_pair hc as hvs₁ n₂
        have hp (rt : LArg) (vs : List LArg) : CAT1 (fun k =>
            allocObj rt (24 + 8 * as.length)
              (1 + (24 + 8 * as.length) * 2 ^ 32 + closureTag * 2 ^ 56) fun p =>
              storeAt i64 (imm64 fid) p 8 <|
              storeAt i32 (imm 32 (d.params.length + as.length * 65536)) p 16 <|
              storeAt i32 (imm 32 0) p 20 <| storeFields p 24 vs (k p)) :=
          CAT1.bind0 (allocObj_cat rt _ _) fun p =>
            CAT0.comp (storeAt_cat i64 _ p 8)
              (CAT0.comp (storeAt_cat i32 _ p 16)
                (CAT0.comp (storeAt_cat i32 _ p 20) (storeFields_cat p 24 vs)))
        obtain ⟨e₂, n₂', h2⟩ := CAT1.toAnyOk (hp c₁.rt vs₁) (hp c₂.rt vs₂) hk h1 n₂
        exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨vs₂, n₂, hvs₂, h2⟩⟩
  | .reset n x => fun h => by
    have hres : ∀ (cc : LCtx) kk, lowerVal env cc ty (.reset n x) kk =
        (cc.var x >>= fun p => lowerReset cc n p.1 kk) := fun _ _ => rfl
    rw [hres] at h; rw [hres]
    exact (cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (lowerReset_cat c₁ n xa₁) (lowerReset_cat c₂ n xa₂) hk) h
  | .reuse x ci upd as => fun h => by
    have hreu : ∀ (cc : LCtx) kk, lowerVal env cc ty (.reuse x ci upd as) kk =
        (do
          let vs ← as.mapM fun a => argAt cc a .tobject
          cc.var x >>= fun p => lowerReuse cc p.1 ci upd vs kk) := fun _ _ => rfl
    rw [hreu] at h; rw [hreu]
    rw [lm_bind_run] at h; rcases h with ⟨vs₁, _, hvs₁, h1⟩
    intro n₂
    obtain ⟨vs₂, hvs₂⟩ := mapM_argAt_tobj_ok_pair hc as hvs₁ n₂
    obtain ⟨e₂, n₂', h2⟩ := (cvar_anyOk hc x
      (f₁ := fun p => lowerReuse c₁ p.1 ci upd vs₁ k₁)
      (f₂ := fun p => lowerReuse c₂ p.1 ci upd vs₂ k₂)
      fun xa₁ xa₂ _ =>
        CAT1.toAnyOk (lowerReuse_cat c₁ xa₁ ci upd vs₁)
          (lowerReuse_cat c₂ xa₂ ci upd vs₂) hk) h1 n₂
    exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨vs₂, n₂, hvs₂, h2⟩⟩
  | .box t x => fun h => by
    dsimp only [lowerVal] at h ⊢
    exact (cvar_anyOk hc x fun xa₁ xa₂ _ {_ _ _} hb => by
      dsimp only at hb ⊢
      exact match t with
      | .uint64 | .usize | .float =>
        CAT1.toAnyOk (boxU64_cat c₁.rt xa₁) (boxU64_cat c₂.rt xa₂) hk hb
      | .uint8 | .uint16 | .uint32 =>
        CAT1.toAnyOk (CAT1.bind (convW_cat _ 64 xa₁) boxSmall_cat)
          (CAT1.bind (convW_cat _ 64 xa₂) boxSmall_cat) hk hb
      | .object | .tobject | .tagged | .erased | .void => hk xa₁ xa₂ hb) h
  | .unbox x =>
    match ty with
    | .uint64 | .usize | .float =>
      cvar_anyOk hc x fun xa₁ xa₂ _ =>
        CAT1.toAnyOk (loadAt_cat i64 xa₁ 8) (loadAt_cat i64 xa₂ 8) hk
    | .object | .tobject | .tagged | .erased | .void | .uint8 | .uint16 | .uint32 =>
      cvar_anyOk hc x fun xa₁ xa₂ _ =>
        CAT1.toAnyOk
          (CAT1.bind (op1_cat i64 (.lshr i64) [xa₁, imm64 1]) (convW_cat 64 _))
          (CAT1.bind (op1_cat i64 (.lshr i64) [xa₂, imm64 1]) (convW_cat 64 _)) hk
  | .isShared x =>
    cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk
        (CAT1.bind (loadAt_cat i32 xa₁ 0) fun rc =>
          CAT1.bind (op1_cat .bool (.cmp .ne i32) [rc, imm 32 1]) boolToU8_cat)
        (CAT1.bind (loadAt_cat i32 xa₂ 0) fun rc =>
          CAT1.bind (op1_cat .bool (.cmp .ne i32) [rc, imm 32 1]) boolToU8_cat) hk

/-- Pairwise `LMAnyOk` across `cases` alternatives. -/
@[expose] def AltsAnyOk : List (LcPat × LM LExpr) → List (LcPat × LM LExpr) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ => p₁ = p₂ ∧ LMAnyOk b₁ b₂ ∧ AltsAnyOk r₁ r₂
  | _, _ => False

private theorem AltsAnyOk.filter (f : LcPat → Bool) :
    ∀ {as₁ as₂}, AltsAnyOk as₁ as₂ →
      AltsAnyOk (as₁.filter fun p => f p.1) (as₂.filter fun p => f p.1)
  | [], [], _ => trivial
  | (p₁, _) :: _, (_, _) :: _, ⟨rfl, hb, hr⟩ => by
    dsimp only [List.filter]; cases f p₁
    · exact AltsAnyOk.filter f hr
    · exact ⟨rfl, hb, AltsAnyOk.filter f hr⟩
  | [], _ :: _, h | _ :: _, [], h => False.elim h

private theorem AltsAnyOk.append :
    ∀ {xs₁ xs₂ ys₁ ys₂},
      AltsAnyOk xs₁ xs₂ → AltsAnyOk ys₁ ys₂ → AltsAnyOk (xs₁ ++ ys₁) (xs₂ ++ ys₂)
  | [], [], _, _, _, hy => hy
  | _ :: _, _ :: _, _, _, ⟨hp, hb, hx⟩, hy => ⟨hp, hb, AltsAnyOk.append hx hy⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => False.elim h

private theorem dispatchAlts_anyOk (tag₁ tag₂ : LArg) (w : Nat) :
    ∀ {as₁ as₂ : List (LcPat × LM LExpr)},
      AltsAnyOk as₁ as₂ → LMAnyOk (dispatchAlts tag₁ w as₁) (dispatchAlts tag₂ w as₂)
  | [], [], _ => fun _ n₂ => ⟨.hlt, n₂, rfl⟩
  | [(_, _)], [(_, _)], ⟨_, hb, _⟩ => hb
  | (p₁, b₁) :: q₁ :: r₁, (_, b₂) :: q₂ :: r₂, ⟨rfl, hb, hqr⟩ => by
    cases p₁ with
    | dflt => exact hb
    | ctor ci _ =>
      dsimp only [dispatchAlts]
      exact CAT1.toAnyOk (op1_cat .bool (.cmp .eq (.bits w)) [tag₁, imm w ci])
        (op1_cat .bool (.cmp .eq (.bits w)) [tag₂, imm w ci])
        fun e₁ e₂ n₁ eo₁ n₁' h n₂ => by
          rw [lm_bind_run] at h; rcases h with ⟨et₁, _, het₁, h1⟩
          rw [lm_bind_run] at h1; rcases h1 with ⟨ef₁, _, hef₁, _⟩
          obtain ⟨et₂, u₂, het₂⟩ := hb het₁ n₂
          obtain ⟨ef₂, v₂, hef₂⟩ := dispatchAlts_anyOk tag₁ tag₂ w hqr hef₁ u₂
          exact ⟨.jnz e₂ et₂ ef₂, v₂, by
            rw [lm_bind_run]; refine ⟨et₂, u₂, het₂, ?_⟩
            rw [lm_bind_run]; exact ⟨ef₂, v₂, hef₂, rfl⟩⟩
  | [], _ :: _, h | _ :: _, [], h
  | [_], _ :: _ :: _, ⟨_, _, h⟩ | _ :: _ :: _, [_], ⟨_, _, h⟩ => False.elim h

theorem lowerCases_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {alts₁ alts₂ : List (LcPat × LM LExpr)} (halts : AltsAnyOk alts₁ alts₂) :
    LMAnyOk (lowerCases c₁ x alts₁) (lowerCases c₂ x alts₂) := fun {_ _ _} h => by
  rw [lowerCases_eq] at h; rw [lowerCases_eq]
  refine (cvar_anyOk hc x fun xa₁ xa₂ xt {_ _ _} hbody => ?_) h
  have hsort := AltsAnyOk.append (halts.filter isCtorPat) (halts.filter fun p => !isCtorPat p)
  rcases h1 : (alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₁, a₁⟩, _ | ⟨b₁, r₁⟩⟩ <;>
  rcases h2 : (alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₂, a₂⟩, _ | ⟨b₂, r₂⟩⟩ <;>
  rw [h1, h2] at hsort <;> rw [h1] at hbody
  · exact fun n₂ => ⟨.hlt, n₂, rfl⟩
  · exact False.elim hsort
  · exact False.elim hsort
  · exact False.elim hsort
  · exact hsort.2.1 hbody
  · exact False.elim hsort.2.2
  · exact False.elim hsort
  · exact False.elim hsort.2.2
  · dsimp only [lowerCasesBody] at hbody ⊢
    by_cases hs : xt.isScalar = true
    · simp only [hs, ↓reduceIte] at hbody ⊢
      exact dispatchAlts_anyOk xa₁ xa₂ xt.width hsort hbody
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      by_cases ho : (xt == .object) = true
      · simp only [ho, ↓reduceIte] at hbody ⊢
        exact CAT1.toAnyOk (loadAt_cat i8 xa₁ 7) (loadAt_cat i8 xa₂ 7)
          (fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 8 hsort) hbody
      · simp only [ho, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
        by_cases htg : (xt == .tagged) = true
        · simp only [htg, ↓reduceIte] at hbody ⊢
          exact CAT1.toAnyOk (op1_cat i64 (.lshr i64) [xa₁, imm64 1])
            (op1_cat i64 (.lshr i64) [xa₂, imm64 1])
            (fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 64 hsort) hbody
        · simp only [htg, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
          have hc_sc (xa : LArg) : CAT1 (fun k => isScalarObj xa fun s =>
              withJoin1 i64 k fun j => do
                let ptr ← loadAt i8 xa 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
                let sc ← lshr64 xa (imm64 1) fun t => pure (j t)
                pure (.jnz s sc ptr)) :=
            CAT1.bind (isScalarObj_cat xa) fun s =>
              withJoin1_cat i64 fun lbl =>
                LMTotal.bind_expr
                  (loadAt_total i8 xa 7 fun t8 => convW_total 8 64 t8 fun t =>
                    LMTotal.pure (.jump lbl [i64] [t])) fun ep =>
                  LMTotal.bind_expr
                    (op1_total i64 _ _ fun t => LMTotal.pure (.jump lbl [i64] [t])) fun es =>
                    LMTotal.pure (.jnz s es ep)
          exact CAT1.toAnyOk (hc_sc xa₁) (hc_sc xa₂)
            (fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 64 hsort) hbody

mutual
/-- Compile-time `.ok` transfer of `lowerCode` across any two `LCtxSameTypes` contexts. -/
theorem lowerCode_sameTypes_ok (env : LEnv) :
    ∀ (code : LcCode) {c₁ c₂ : LCtx},
      LCtxSameTypes c₁ c₂ → LMAnyOk (lowerCode env c₁ code) (lowerCode env c₂ code)
  | .let_ x ty v k, c₁, c₂, hc => fun h => by
    conv at h => lhs; arg 1; unfold lowerCode
    conv => ext n₂; arg 1; ext e₂; arg 1; ext n₂'; lhs; arg 1; unfold lowerCode
    cases hst₁ : selfTailJump? c₁ (.let_ x ty v k) with
    | some jump₁ =>
      rw [hst₁] at h
      unfold selfTailJump? at hst₁
      cases v <;> try (cases hst₁; done)
      rename_i f as
      cases hl₁ : c₁.loop? <;> rw [hl₁] at hst₁
      · cases hst₁
      · dsimp only at hst₁
        by_cases his₁ : isSelfTail c₁.fn c₁.params.length (.let_ x ty (.fap f as) k) = true
        · simp only [his₁, ↓reduceIte, Option.some.injEq] at hst₁; subst hst₁
          have his₂ : isSelfTail c₂.fn c₂.params.length (.let_ x ty (.fap f as) k) = true := by
            rw [← hc.1, ← hc.2.2.1]; exact his₁
          have hl₂_some : c₂.loop?.isSome = true := by rw [← hc.2.2.2.1, hl₁]; rfl
          cases hl₂ : c₂.loop? with
          | none => rw [hl₂] at hl₂_some; cases hl₂_some
          | some lbl₂ =>
            have hst₂ : selfTailJump? c₂ (.let_ x ty (.fap f as) k) = some (do
                let args ← (as.zip c₂.params).mapM fun (a, t) => argAt c₂ a t
                pure (.jump lbl₂ (c₂.params.map LcTy.toTTy) args)) := by
              unfold selfTailJump?; simp [hl₂, his₂]
            rw [hst₂]; intro n₂
            rw [lm_bind_run] at h; rcases h with ⟨args₁, _, ha₁, _⟩
            rw [hc.2.2.1] at ha₁
            obtain ⟨args₂, ha₂⟩ := mapM_zip_tys_ok_pair hc as c₂.params ha₁ n₂
            exact ⟨.jump lbl₂ (c₂.params.map LcTy.toTTy) args₂, n₂,
              by rw [lm_bind_run]; exact ⟨args₂, n₂, ha₂, rfl⟩⟩
        · simp [his₁] at hst₁
    | none =>
      rw [hst₁] at h
      have hst₂ : selfTailJump? c₂ (.let_ x ty v k) = none := by
        unfold selfTailJump? at hst₁ ⊢
        cases v <;> try rfl
        rw [← hc.1, ← hc.2.2.1]
        cases hl₁ : c₁.loop? <;> cases hl₂ : c₂.loop?
        · rfl
        · have hs := hc.2.2.2.1; rw [hl₁, hl₂] at hs; cases hs
        · rfl
        · rw [hl₁] at hst₁; dsimp only at hst₁
          split at hst₁
          · cases hst₁
          · rename_i hnot; simp [hnot]
      rw [hst₂]
      exact (lowerVal_anyOk env hc ty v fun r₁ r₂ =>
        lowerCode_sameTypes_ok env k (hc.bind x ty r₁ r₂)) h
  | .jp j ps b k, c₁, c₂, hc => fun h n₂ => by
    conv at h => lhs; arg 1; unfold lowerCode
    conv => arg 1; ext e₂; arg 1; ext n₂'; lhs; arg 1; unfold lowerCode
    let ts := ps.map (·.ty.toTTy)
    have hpvs_eq : (ps.mapM fun p => freshVar p.ty.toTTy) = ts.mapM freshVar := by
      dsimp only [ts]; clear h
      induction ps with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons, List.mapM_cons, ih]
    rw [lm_bind_run] at h; rcases h with ⟨lbl₁, s₁, _, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨pvs₁, _, hpvs₁, h2⟩
    rw [hpvs_eq, mapM_freshVar_run, Except.ok.injEq, Prod.mk.injEq] at hpvs₁
    rcases hpvs₁ with ⟨rfl, _⟩
    rw [lm_bind_run] at h2; rcases h2 with ⟨_, _, heb₁, h3⟩
    rw [lm_bind_run] at h3; rcases h3 with ⟨_, _, hek₁, _⟩
    have hc' : LCtxSameTypes
        { c₁ with jps := (j, lbl₁, ps.map (·.ty)) :: c₁.jps }
        { c₂ with jps := (j, n₂, ps.map (·.ty)) :: c₂.jps } :=
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, fun j₀ l₁ ts₀ hj => by
        dsimp only [List.lookup] at hj ⊢
        cases hjj : j₀ == j
        · simp only [hjj] at hj ⊢; exact hc.2.2.2.2.2 j₀ l₁ ts₀ hj
        · simp only [hjj, Option.some.injEq, Prod.mk.injEq] at hj
          rcases hj with ⟨_, rfl⟩; exact ⟨n₂, rfl⟩⟩
    have hlen₁ : ((mkFreshVars ts s₁).map vArg).length = ps.length := by
      rw [List.length_map, mkFreshVars_length]; simp [ts]
    have hlen₂ : ((mkFreshVars ts (n₂ + 1)).map vArg).length = ps.length := by
      rw [List.length_map, mkFreshVars_length]; simp [ts]
    obtain ⟨eb₂, q₂, heb₂⟩ := lowerCode_sameTypes_ok env b
      (hc'.bindAll ps hlen₁ hlen₂) heb₁ (n₂ + 1 + ts.length)
    obtain ⟨ek₂, r₂, hek₂⟩ := lowerCode_sameTypes_ok env k hc' hek₁ q₂
    refine ⟨.group [(n₂, mkFreshVars ts (n₂ + 1), eb₂)] ek₂, r₂, ?_⟩
    rw [lm_bind_run]; refine ⟨n₂, n₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨mkFreshVars ts (n₂ + 1), n₂ + 1 + ts.length,
      by rw [hpvs_eq]; exact mapM_freshVar_run ts (n₂ + 1), ?_⟩
    rw [lm_bind_run]; refine ⟨eb₂, q₂, heb₂, ?_⟩
    rw [lm_bind_run]; exact ⟨ek₂, r₂, hek₂, rfl⟩
  | .jmp j as, c₁, c₂, hc => fun h n₂ => by
    unfold lowerCode at h ⊢
    cases hj₁ : c₁.jps.lookup j with
    | none => rw [hj₁] at h; cases h
    | some p =>
      rcases p with ⟨lbl₁, ts⟩; rw [hj₁] at h; dsimp only at h
      obtain ⟨lbl₂, hj₂⟩ := hc.2.2.2.2.2 j lbl₁ ts hj₁
      rw [hj₂]; dsimp only
      by_cases hlen_ok : (as.length != ts.length) = true
      · simp only [hlen_ok, ↓reduceIte] at h; cases h
      · simp only [hlen_ok, Bool.false_eq_true, ↓reduceIte] at h ⊢
        rw [lm_bind_run] at h; rcases h with ⟨args₁, _, ha₁, _⟩
        obtain ⟨args₂, ha₂⟩ := mapM_zip_tys_ok_pair hc as ts ha₁ n₂
        exact ⟨.jump lbl₂ (ts.map LcTy.toTTy) args₂, n₂,
          by rw [lm_bind_run]; exact ⟨args₂, n₂, ha₂, rfl⟩⟩
  | .cases x alts, c₁, c₂, hc =>
    lowerCases_anyOk hc x (lowerAlts_sameTypes_ok env alts hc)
  | .ret a, c₁, c₂, hc => fun h n₂ => by
    unfold lowerCode at h ⊢
    rw [lm_bind_run] at h; rcases h with ⟨r₁, _, hr₁, _⟩
    rw [hc.2.1] at hr₁
    obtain ⟨r₂, hr₂⟩ := argAt_ok_pair hc a c₂.retTy hr₁ n₂
    exact ⟨.ret [c₂.retTy.toTTy] [r₂], n₂, by rw [lm_bind_run]; exact ⟨r₂, n₂, hr₂, rfl⟩⟩
  | .unreach, _, _, _ => fun _ n₂ => by unfold lowerCode; exact ⟨_, n₂, rfl⟩
  | .oset x i y k, c₁, c₂, hc =>
    cvar_anyOk hc x fun xa₁ xa₂ _ _ _ _ h n₂ => by
      rw [lm_bind_run] at h; rcases h with ⟨ya₁, _, hy₁, h1⟩
      obtain ⟨ya₂, hy₂⟩ := argAt_ok_pair hc y .tobject hy₁ n₂
      obtain ⟨e₂, n₂', h2⟩ := CAT0.toAnyOk (storeAt_cat i64 ya₁ xa₁ (8 + 8 * i))
        (storeAt_cat i64 ya₂ xa₂ (8 + 8 * i)) (lowerCode_sameTypes_ok env k hc) h1 n₂
      exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨ya₂, n₂, hy₂, h2⟩⟩
  | .uset x i y k, c₁, c₂, hc =>
    cvar_anyOk hc y fun ya₁ ya₂ _ =>
      cvar_anyOk hc x fun xa₁ xa₂ _ =>
        CAT0.toAnyOk (storeAt_cat i64 ya₁ xa₁ (8 + 8 * i))
          (storeAt_cat i64 ya₂ xa₂ (8 + 8 * i)) (lowerCode_sameTypes_ok env k hc)
  | .sset x n o y t k, c₁, c₂, hc => fun h n₂ => by
    conv at h => lhs; arg 1; unfold lowerCode
    conv => arg 1; ext e₂; arg 1; ext n₂'; lhs; arg 1; unfold lowerCode
    rw [lm_bind_run] at h; rcases h with ⟨ya₁, _, hy₁, h1⟩
    obtain ⟨ya₂, hy₂⟩ := argAt_ok_pair hc (.var y) t hy₁ n₂
    obtain ⟨e₂, n₂', h2⟩ := (cvar_anyOk hc x
      (f₁ := fun p => storeAt t.toTTy ya₁ p.1 (8 + 8 * n + o) (lowerCode env c₁ k))
      (f₂ := fun p => storeAt t.toTTy ya₂ p.1 (8 + 8 * n + o) (lowerCode env c₂ k))
      fun xa₁ xa₂ _ =>
        CAT0.toAnyOk (storeAt_cat t.toTTy ya₁ xa₁ (8 + 8 * n + o))
          (storeAt_cat t.toTTy ya₂ xa₂ (8 + 8 * n + o))
          (lowerCode_sameTypes_ok env k hc)) h1 n₂
    exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨ya₂, n₂, hy₂, h2⟩⟩
  | .setTag x cidx k, c₁, c₂, hc =>
    cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (storeAt_cat i8 (imm 8 cidx) xa₁ 7)
        (storeAt_cat i8 (imm 8 cidx) xa₂ 7) (lowerCode_sameTypes_ok env k hc)
  | .inc x n chk k, c₁, c₂, hc =>
    cvar_anyOk hc x fun xa₁ xa₂ xt =>
      CAT0.toAnyOk (emitInc_cat xa₁ xt n chk) (emitInc_cat xa₂ xt n chk)
        (lowerCode_sameTypes_ok env k hc)
  | .dec x n chk k, c₁, c₂, hc =>
    cvar_anyOk hc x fun xa₁ xa₂ xt =>
      CAT0.toAnyOk (emitDec_cat c₁.rt xa₁ xt n chk) (emitDec_cat c₂.rt xa₂ xt n chk)
        (lowerCode_sameTypes_ok env k hc)
  | .del x k, c₁, c₂, hc =>
    cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (call0_cat "lcnf_free_obj" [i64, i64] [c₁.rt, xa₁])
        (call0_cat "lcnf_free_obj" [i64, i64] [c₂.rt, xa₂]) (lowerCode_sameTypes_ok env k hc)

private theorem lowerAlts_sameTypes_ok (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {c₁ c₂ : LCtx},
      LCtxSameTypes c₁ c₂ → AltsAnyOk (lowerAlts env c₁ alts) (lowerAlts env c₂ alts)
  | [], _, _, _ => trivial
  | (_, b) :: rest, _, _, hc =>
    ⟨rfl, lowerCode_sameTypes_ok env b hc, lowerAlts_sameTypes_ok env rest hc⟩
end

end LeanQbe.T.LeanLCNF.Passes.Control
