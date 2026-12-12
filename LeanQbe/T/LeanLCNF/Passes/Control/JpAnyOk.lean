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

namespace LeanQbe.T.LeanLCNF.Passes.Control

open LeanQbe.T
open LeanQbe.T.Frontend.C0 (LExpr LVar LArg LOp)
open LeanQbe.T.LeanLCNF

private def Ok (m₁ m₂ : LM LExpr) : Prop := True → LMAnyOk m₁ m₂
private theorem Ok.mk {m₁ m₂ : LM LExpr} (h : LMAnyOk m₁ m₂) : Ok m₁ m₂ := fun _ => h
private theorem Ok.out {m₁ m₂ : LM LExpr} (h : Ok m₁ m₂) : LMAnyOk m₁ m₂ := h trivial
private theorem Ok.lf {msg : String} {y : LM LExpr} : Ok (lfail msg) y :=
  fun _ => LMAnyOk.lfail msg y
private theorem Ok.rt {rt₁ rt₂ : LArg} {fn₁ fn₂ : String} {as₁ as₂ : List LArg}
    {w₁ w₂ : Nat} {k₁ k₂ : LArg → LM LExpr} (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    Ok (rtCall1 rt₁ fn₁ as₁ w₁ k₁) (rtCall1 rt₂ fn₂ as₂ w₂ k₂) :=
  Ok.mk (CAT1.toAnyOk (rtCall1_cat rt₁ fn₁ as₁ w₁) (rtCall1_cat rt₂ fn₂ as₂ w₂) hk)
private theorem eqOk {α : Type} [DecidableEq α] (f₁ f₂ : α → LM LExpr) (x s : α)
    (ht : Ok (f₁ s) (f₂ s)) (he : x ≠ s → Ok (f₁ x) (f₂ x)) : Ok (f₁ x) (f₂ x) :=
  if h : x = s then h ▸ ht else he h
private theorem dite_hd {α : Type} {f : List String → α} {x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (y :: tl)) h else f (x :: tl)) =
      f (x :: tl) := if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd2 {α : Type} {f : List String → α} {a x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (a :: y :: tl)) h
     else f (a :: x :: tl)) = f (a :: x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_hd3 {α : Type} {f : List String → α} {a b x y : String} {tl : List String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f (a :: b :: y :: tl)) h
     else f (a :: b :: x :: tl)) = f (a :: b :: x :: tl) :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_f2 {α : Type} {f : String → String → α} {x y b : String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f y b) h else f x b) = f x b :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h
private theorem dite_f2r {α : Type} {f : String → String → α} {a x y : String} :
    (if h : x = y then Eq.ndrec_symm (motive := fun _ => α) (f a y) h else f a x) = f a x :=
  if h : x = y then by subst h; exact dite_eq_left rfl else dite_eq_right h

section LenDispatch
variable {f₁ f₂ : List LArg → LM LExpr} {as₁ as₂ : List LArg}
private theorem by_len_nil (hc : ∀ a t y, Ok (f₁ (a :: t)) y) (h0 : Ok (f₁ []) (f₂ [])) :
    as₁.length = as₂.length → Ok (f₁ as₁) (f₂ as₂) := by
  intro h; cases as₁ with
  | nil => cases as₂ with | nil => exact h0 | cons _ _ => cases h
  | cons a t => exact hc a t _
private theorem by_len_step (h0 : ∀ y, Ok (f₁ []) y)
    (hc : ∀ {a₁ t₁ a₂ t₂}, t₁.length = t₂.length → Ok (f₁ (a₁ :: t₁)) (f₂ (a₂ :: t₂))) :
    as₁.length = as₂.length → Ok (f₁ as₁) (f₂ as₂) := by
  intro h; cases as₁ with
  | nil => exact h0 _
  | cons a₁ t₁ => cases as₂ with | nil => cases h | cons a₂ t₂ => exact hc (Nat.succ.inj h)
private theorem by_len_step' (h0 : Ok (f₁ []) (f₂ []))
    (hc : ∀ {a₁ t₁ a₂ t₂}, t₁.length = t₂.length → Ok (f₁ (a₁ :: t₁)) (f₂ (a₂ :: t₂))) :
    as₁.length = as₂.length → Ok (f₁ as₁) (f₂ as₂) := by
  intro h; cases as₁ with
  | nil => cases as₂ with | nil => exact h0 | cons _ _ => cases h
  | cons a₁ t₁ => cases as₂ with | nil => cases h | cons a₂ t₂ => exact hc (Nat.succ.inj h)
private theorem by_len_nil'
    (hc : ∀ {a₁ t₁ a₂ t₂}, t₁.length = t₂.length → Ok (f₁ (a₁ :: t₁)) (f₂ (a₂ :: t₂)))
    (h0 : Ok (f₁ []) (f₂ [])) : as₁.length = as₂.length → Ok (f₁ as₁) (f₂ as₂) :=
  by_len_step' h0 hc
end LenDispatch

private theorem tagBin_cat (rt : LArg) (slowFn : Sym) (code resW : Nat) (a b : LArg)
    {fast : LM LExpr → (LArg → LExpr) → LM LExpr}
    (hfast : ∀ lbl (slow : LM LExpr), LMTotal slow →
      LMTotal (fast slow (fun r => .jump lbl [.bits resW] [r]))) :
    CAT1 (tagBin rt slowFn code resW a b fast) :=
  ⟨fun k m e m' h => by
    unfold tagBin and64 at h
    obtain ⟨ab, m1, e1, m1', h1⟩ := (op1_cat i64 (.and i64) [a, b]).1 _ m e m' h
    obtain ⟨both, m2, e2, m2', h2⟩ := (isScalarObj_cat ab).1 _ m1 e1 m1' h1
    exact (withJoin1_cat (.bits resW) fun lbl => by
      have hsl : LMTotal
          (call1 slowFn [i64, i64, i64, i64] i64 [rt, imm64 code, a, b] fun r =>
            convW 64 resW r fun r' => pure (.jump lbl [.bits resW] [r'])) :=
        call1_total _ _ _ _ fun r => convW_total 64 resW r fun r' =>
          LMTotal.pure (.jump lbl [.bits resW] [r'])
      exact LMTotal.bind_expr (hfast lbl _ hsl) fun ef =>
        LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz both ef es)).1 k m2 e2 m2' h2,
   tagBin_total rt slowFn code resW a b hfast⟩

private theorem uintOfNat_cat (rt : LArg) (w : Nat) (a : LArg) : CAT1 (uintOfNat rt w a) :=
  ⟨fun k m e m' h => by
    unfold uintOfNat at h
    obtain ⟨s, m1, e1, m1', h1⟩ := (isScalarObj_cat a).1 _ m e m' h
    exact (withJoin1_cat (.bits w) fun lbl =>
      LMTotal.bind_expr
        (call1_total _ _ _ _ fun r => convW_total 64 w r fun r' =>
          LMTotal.pure (.jump lbl [.bits w] [r'])) fun es =>
        LMTotal.bind_expr
          (op1_total i64 _ _ fun x => convW_total 64 w x fun r' =>
            LMTotal.pure (.jump lbl [.bits w] [r'])) fun ef =>
          LMTotal.pure (.jnz s ef es)).1 k m1 e1 m1' h1,
   uintOfNat_total rt w a⟩

private theorem uintToNat_cat (rt : LArg) (w : Nat) (a : LArg) : CAT1 (uintToNat rt w a) := by
  unfold uintToNat
  by_cases hw : w < 64
  · simp only [hw, ↓reduceIte]
    exact CAT1.bind (convW_cat w 64 a) boxSmall_cat
  · simp only [hw, ↓reduceIte]
    exact CAT1.bind (convW_cat w 64 a) fun x =>
      withJoin1_cat i64 fun lbl =>
        LMTotal.bind_expr
          (call1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
          LMTotal.bind_expr
            (boxSmall_total x fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ef =>
          op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok =>
            LMTotal.pure (.jnz ok ef es)

private theorem natBin_ok {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} {op : String} {resW : Nat}
    {f₁ f₂ : LM LExpr → (LArg → LExpr) → LM LExpr}
    {k₁ k₂ : LArg → LM LExpr} (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂))
    (h₁ : ∀ lbl slow, LMTotal slow → LMTotal (f₁ slow fun r => .jump lbl [.bits resW] [r]))
    (h₂ : ∀ lbl slow, LMTotal slow → LMTotal (f₂ slow fun r => .jump lbl [.bits resW] [r])) :
    Ok (natBin rt₁ op resW a₁ b₁ f₁ k₁) (natBin rt₂ op resW a₂ b₂ f₂ k₂) :=
  Ok.mk (CAT1.toAnyOk (tagBin_cat rt₁ "lcnf_nat_slow" (natOpCode op) resW a₁ b₁ h₁)
    (tagBin_cat rt₂ "lcnf_nat_slow" (natOpCode op) resW a₂ b₂ h₂) hk)

private theorem natDivMod_ok {rt₁ rt₂ a₁ a₂ b₁ b₂ z₁ z₂ : LArg} {op : String}
    (code : OpCode [i64, i64] [i64]) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    Ok (natBin rt₁ op 64 a₁ b₁ (fun _ j => lshr64 b₁ (imm64 1) fun y =>
      cmpOp .eq 64 y (imm64 0) fun c => do
        let e ← lshr64 a₁ (imm64 1) fun x =>
          LeanLCNF.op1 i64 code [x, y] fun q => boxSmall q fun r => pure (j r)
        pure (.jnz c (j z₁) e)) k₁)
      (natBin rt₂ op 64 a₂ b₂ (fun _ j => lshr64 b₂ (imm64 1) fun y =>
        cmpOp .eq 64 y (imm64 0) fun c => do
          let e ← lshr64 a₂ (imm64 1) fun x =>
            LeanLCNF.op1 i64 code [x, y] fun q => boxSmall q fun r => pure (j r)
          pure (.jnz c (j z₂) e)) k₂) := by
  refine natBin_ok hk ?_ ?_ <;>
    exact fun _ _ _ => op1_total i64 _ _ fun _ => op1_total .bool _ _ fun _ =>
      LMTotal.bind_expr (op1_total i64 _ _ fun _ => op1_total i64 _ _ fun q =>
        boxSmall_total q fun _ => LMTotal.pure _) fun _ => LMTotal.pure _

private theorem natCmp_ok {rt₁ rt₂ a₁ a₂ b₁ b₂ : LArg} {op : String} (o : CmpOp)
    {k₁ k₂ : LArg → LM LExpr} (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    Ok (natBin rt₁ op 8 a₁ b₁
        (fun _ j => cmpOp o 64 a₁ b₁ fun c => boolToU8 c fun r => pure (j r)) k₁)
      (natBin rt₂ op 8 a₂ b₂
        (fun _ j => cmpOp o 64 a₂ b₂ fun c => boolToU8 c fun r => pure (j r)) k₂) := by
  refine natBin_ok hk ?_ ?_ <;>
    exact fun _ _ _ => op1_total .bool _ _ fun c => boolToU8_total c fun _ => LMTotal.pure _

private theorem natPred_cat (rt a : LArg) :
    CAT1 (fun k => isScalarObj a fun s => withJoin1 i64 k fun j => do
      let slow ← rtCall1 rt "lcnf_nat_slow" [imm64 (natOpCode "pred"), a, imm64 1] 64 fun r =>
        pure (j r)
      let fast ← cmpOp .eq 64 a (imm64 1) fun z => do
        let e ← sub64 a (imm64 2) fun r => pure (j r); pure (.jnz z (j (imm64 1)) e)
      pure (.jnz s fast slow)) :=
  CAT1.bind (isScalarObj_cat a) fun s => withJoin1_cat i64 fun lbl =>
    LMTotal.bind_expr (rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
    LMTotal.bind_expr (op1_total .bool _ _ fun z => LMTotal.bind_expr
      (op1_total i64 _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun esub =>
      LMTotal.pure (.jnz z (.jump lbl [i64] [imm64 1]) esub)) fun ef =>
    LMTotal.pure (.jnz s ef es)

public theorem natPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (natPrim rt₁ op as₁ k₁) (natPrim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (natPrim rt₁ · as₁ k₁) (natPrim rt₂ · as₂ k₂) op
  refine g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ => g "div" ?_ fun _ =>
    g "mod" ?_ fun _ => g "decEq" ?_ fun _ => g "beq" ?_ fun _ => g "decLt" ?_ fun _ =>
    g "blt" ?_ fun _ => g "decLe" ?_ fun _ => g "ble" ?_ fun _ => g "shiftRight" ?_ fun _ =>
    g "land" ?_ fun _ => g "lor" ?_ fun _ => g "xor" ?_ fun _ => g "shiftLeft" ?_ fun _ =>
    g "pred" ?_ fun _ => g "pow" ?_ fun _ => g "gcd" ?_ fun _ => g "log2" ?_ fun _ =>
    g "reprFast" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22} :
        natPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 h21 h22 = h22 op as₁ := by
      unfold natPrim.match_1; simp only [*, dite_false]
    unfold natPrim; rw [hm]; exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals (apply by_len_nil; exact fun _ _ _ => Ok.lf)
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ hsl => op1_total i64 (.sub i64) _ fun _ =>
        op1_total i64 (.add i64) _ fun _ => op1_total .bool (.cmp .ult i64) _ fun _ =>
        LMTotal.bind_expr hsl fun _ => LMTotal.pure _
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ _ => op1_total .bool (.cmp .ult i64) _ fun _ =>
        LMTotal.bind_expr (op1_total i64 (.sub i64) _ fun _ =>
          op1_total i64 (.add i64) _ fun _ => LMTotal.pure _) fun _ => LMTotal.pure _
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ hsl => op1_total i64 (.lshr i64) _ fun _ =>
        op1_total i64 (.lshr i64) _ fun _ => op2_total i64 i64 (.umulw 64) _ fun lo _ =>
        op1_total i64 (.lshr i64) _ fun _ => op1_total i64 (.or i64) _ fun _ =>
        op1_total .bool (.cmp .ne i64) _ fun _ =>
        LMTotal.bind_expr (boxSmall_total lo fun _ => LMTotal.pure _) fun _ =>
        LMTotal.bind_expr hsl fun _ => LMTotal.pure _
  · exact natDivMod_ok (.udiv 64) hk
  · exact natDivMod_ok (.urem 64) hk
  rotate_left 6
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ _ => op1_total i64 (.lshr i64) _ fun _ =>
        op1_total .bool (.cmp .ult i64) _ fun _ =>
        LMTotal.bind_expr (op1_total i64 (.add i64) _ fun _ =>
          op1_total i64 (.lshr i64) _ fun x =>
          boxSmall_total x fun _ => LMTotal.pure _) fun _ => LMTotal.pure _
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ _ => op1_total i64 (.and i64) _ fun _ => LMTotal.pure _
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ _ => op1_total i64 (.or i64) _ fun _ => LMTotal.pure _
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ _ => op1_total i64 (.xor i64) _ fun _ =>
        op1_total i64 (.or i64) _ fun _ => LMTotal.pure _
  · refine natBin_ok hk ?_ ?_ <;>
      exact fun _ _ hsl => op1_total i64 (.lshr i64) _ fun _ =>
        op1_total .bool (.cmp .ult i64) _ fun _ =>
        LMTotal.bind_expr
          (op1_total i64 (.lshr i64) _ fun _ => op1_total i64 (.shl i64) _ fun z =>
           op1_total i64 (.lshr i64) _ fun _ => op1_total .bool (.cmp .eq i64) _ fun _ =>
           op1_total i64 (.lshr i64) _ fun _ => op1_total .bool (.cmp .eq i64) _ fun _ =>
           LMTotal.bind_expr (boxSmall_total z fun _ => LMTotal.pure _) fun _ =>
           LMTotal.bind_expr hsl fun _ => LMTotal.bind_expr hsl fun _ => LMTotal.pure _)
          fun _ => LMTotal.bind_expr hsl fun _ => LMTotal.pure _
  · rename_i a₁ _ a₂ _; exact Ok.mk (CAT1.toAnyOk (natPred_cat rt₁ a₁) (natPred_cat rt₂ a₂) hk)
  iterate 4 exact Ok.rt hk
  all_goals exact natCmp_ok _ hk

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

public theorem uintPrim_anyOk (rt₁ rt₂ : LArg) (w : Nat) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (uintPrim rt₁ w op as₁ k₁) (uintPrim rt₂ w op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (uintPrim rt₁ w · as₁ k₁) (uintPrim rt₂ w · as₂ k₂) op
  refine g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ => g "land" ?_ fun _ =>
    g "lor" ?_ fun _ => g "xor" ?_ fun _ => g "shiftLeft" ?_ fun _ => g "shiftRight" ?_ fun _ =>
    g "complement" ?_ fun _ => g "neg" ?_ fun _ => g "div" ?_ fun _ => g "mod" ?_ fun _ =>
    g "decEq" ?_ fun _ => g "beq" ?_ fun _ => g "decLt" ?_ fun _ => g "blt" ?_ fun _ =>
    g "decLe" ?_ fun _ => g "ble" ?_ fun _ => g "ofNat" ?_ fun _ => g "ofNatLT" ?_ fun _ =>
    g "ofBitVec" ?_ fun _ => g "toNat" ?_ fun _ => g "toBitVec" ?_ fun _ => g "repr" ?_ fun _ =>
    g "toUInt8" ?_ fun _ => g "toUInt16" ?_ fun _ => g "toUInt32" ?_ fun _ =>
    g "toUInt64" ?_ fun _ => g "toUSize" ?_ fun _ => g "toFloat" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
         h24 h25 h26 h27 h28 h29 h30 h31 h32} :
        uintPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 = h32 op as₁ := by
      unfold uintPrim.match_1; simp only [*, dite_false]
    unfold uintPrim; rw [hm]; exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals try (apply by_len_nil; exact fun _ _ _ => Ok.lf)
  all_goals first
    | exact Ok.mk (CAT1.toAnyOk (op1_cat (.bits w) _ [_, _]) (op1_cat (.bits w) _ [_, _]) hk)
    | exact Ok.mk (CAT1.toAnyOk (op1_cat (.bits w) _ [_]) (op1_cat (.bits w) _ [_]) hk)
    | exact Ok.mk (CAT1.toAnyOk (convW_cat w _ _) (convW_cat w _ _) hk)
    | exact Ok.mk (CAT1.toAnyOk (uintToNat_cat rt₁ w _) (uintToNat_cat rt₂ w _) hk)
    | skip
  · exact Ok.mk (CAT1.toAnyOk (uintShift_cat w (.shl _) _ _) (uintShift_cat w (.shl _) _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (uintShift_cat w (.lshr _) _ _) (uintShift_cat w (.lshr _) _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (uintDivMod_cat w (.udiv w) _ _ _)
      (uintDivMod_cat w (.udiv w) _ _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (uintDivMod_cat w (.urem w) _ _ _)
      (uintDivMod_cat w (.urem w) _ _ _) hk)
  rotate_left 6
  · exact Ok.mk (CAT1.toAnyOk (uintOfNat_cat rt₁ w _) (uintOfNat_cat rt₂ w _) hk)
  · intro ht; rename_i t₁ _ t₂
    rcases t₁ with _ | ⟨_, _ | _⟩ <;> rcases t₂ with _ | ⟨_, _ | _⟩ <;>
      first | exact Ok.mk (CAT1.toAnyOk (uintOfNat_cat rt₁ w _) (uintOfNat_cat rt₂ w _) hk)
            | exact Ok.lf | cases ht
  · exact Ok.mk (CAT1.toAnyOk
      (CAT1.bind0 (uintOfNat_cat rt₁ w _) fun _ => emitDec1_cat rt₁ _ .tobject true)
      (CAT1.bind0 (uintOfNat_cat rt₂ w _) fun _ => emitDec1_cat rt₂ _ .tobject true) hk)
  · exact Ok.mk (CAT1.toAnyOk
      (CAT1.bind (uintToNat_cat rt₁ w _) fun n => rtCall1_cat rt₁ _ [n] 64)
      (CAT1.bind (uintToNat_cat rt₂ w _) fun n => rtCall1_cat rt₂ _ [n] 64) hk)
  · exact Ok.mk (CAT1.toAnyOk
      (CAT1.bind (convW_cat w 64 _) fun x => rtCall1_cat rt₁ _ [imm64 15, x] 64)
      (CAT1.bind (convW_cat w 64 _) fun x => rtCall1_cat rt₂ _ [imm64 15, x] 64) hk)
  all_goals exact Ok.mk (CAT1.toAnyOk (uintCmp_cat _ w _ _) (uintCmp_cat _ w _ _) hk)

public theorem arrayPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (arrayPrim rt₁ op as₁ k₁) (arrayPrim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (arrayPrim rt₁ · as₁ k₁) (arrayPrim rt₂ · as₂ k₂) op
  refine g "empty" ?_ fun _ => g "mkEmpty" ?_ fun _ => g "emptyWithCapacity" ?_ fun _ =>
    g "mk" ?_ fun _ => g "toList" ?_ fun _ => g "push" ?_ fun _ => g "replicate" ?_ fun _ =>
    g "size" ?_ fun _ => g "usize" ?_ fun _ => g "get!Internal" ?_ fun _ =>
    g "get!InternalBorrowed" ?_ fun _ => g "getInternal" ?_ fun _ =>
    g "getInternalBorrowed" ?_ fun _ => g "uget" ?_ fun _ => g "ugetBorrowed" ?_ fun _ =>
    g "set!" ?_ fun _ => g "set" ?_ fun _ => g "uset" ?_ fun _ => g "pop" ?_ fun _ =>
    g "swap" ?_ fun _ => g "swapIfInBounds" ?_ fun _ => g "propagateMark" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23} :
        arrayPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 h18 h19 h20 h21 h22 h23 = h23 op as₁ := by
      unfold arrayPrim.match_1; simp only [*, dite_false]
    unfold arrayPrim; rw [hm]; exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals (apply by_len_nil; exact fun _ _ _ => Ok.lf)
  all_goals first
    | exact Ok.rt hk
    | exact Ok.mk (CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 _ 8) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 _ 8) boxSmall_cat) hk)
    | exact Ok.mk (CAT1.toAnyOk (loadAt_cat i64 _ 8) (loadAt_cat i64 _ 8) hk)
    | exact Ok.mk (hk _ _)

private theorem runExtPrim_anyOk (rt₁ rt₂ : LArg) (parts : List String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (runExtPrim rt₁ parts as₁ k₁) (runExtPrim rt₂ parts as₂ k₂) := by
  unfold runExtPrim; rw [hlen]
  cases extPrimSpec? parts as₂.length with
  | none => dsimp only; exact LMAnyOk.lfail _ _
  | some act =>
    cases act with
    | rtCall fn specs rw =>
      dsimp only
      exact CAT1.toAnyOk (rtCall1_cat rt₁ fn _ rw) (rtCall1_cat rt₂ fn _ rw) hk
    | rtSpill0Call sidx fn specs rw =>
      dsimp only
      have hc (rt : LArg) (as : List LArg) :
          CAT1 (fun k =>
            convW (argBitsWidth (as.getD sidx (imm64 0))) 64 (as.getD sidx (imm64 0)) fun s64 =>
              storeAt i64 s64 rt 0
                (rtCall1 rt fn (specs.map (evalExtArgSpec as)) rw k)) :=
        CAT1.bind (convW_cat _ 64 _) fun s64 =>
          ⟨fun k n e n' h => by
            obtain ⟨m, eg, m', hg⟩ := (storeAt_cat i64 s64 rt 0).1 _ n e n' h
            exact (rtCall1_cat rt fn _ rw).1 k m eg m' hg,
           fun hk' => (storeAt_cat i64 s64 rt 0).2 ((rtCall1_cat rt fn _ rw).2 hk')⟩
      exact fun {_ _ _} h => CAT1.toAnyOk (hc rt₁ as₁) (hc rt₂ as₂) hk h
    | constImm w v =>
      dsimp only
      exact hk (imm w v) (imm w v)

public theorem stringPrim_anyOk (rt₁ rt₂ : LArg) (parts : List String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (stringPrim rt₁ parts as₁ k₁) (stringPrim rt₂ parts as₂ k₂) := by
  apply Ok.out
  have hx {bs₁ bs₂ : List LArg} (h : bs₁.length = bs₂.length) :
      Ok (runExtPrim rt₁ ("String" :: parts) bs₁ k₁) (runExtPrim rt₂ ("String" :: parts) bs₂ k₂) :=
    Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ h hk)
  rcases as₁ with _ | ⟨s₁, _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩⟩
  · rcases as₂ with _ | _ <;> try cases hlen
    exact hx rfl
  · rcases as₂ with _ | ⟨s₂, _ | _⟩ <;> try cases hlen
    let g := eqOk (stringPrim rt₁ · [s₁] k₁) (stringPrim rt₂ · [s₂] k₂) parts
    refine g ["length"] ?_ fun h1 => g ["Internal", "length"] ?_ fun h2 =>
      g ["utf8ByteSize"] ?_ fun h3 => g ["toListImpl"] ?_ fun h4 => g ["data"] ?_ fun h5 =>
      g ["ofList"] ?_ fun h6 => g ["mk"] ?_ fun h7 => ?_
    rotate_right 1
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8} :
          stringPrim.match_1 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 = f8 parts := by
        unfold stringPrim.match_1
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h3 h4 h5 h6 h7
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h2
          by_cases hp0 : p0 = "Internal"
          · subst hp0; simp only [true_and] at h2
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd]
        · simp only [dite_hd, dite_hd2]
      unfold stringPrim; dsimp only; rw [hm, hm]; exact hx rfl
    all_goals first
      | exact Ok.rt hk
      | exact Ok.mk (CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 s₁ 24) boxSmall_cat)
          (CAT1.bind (loadAt_cat i64 s₂ 24) boxSmall_cat) hk)
      | exact Ok.mk (CAT1.toAnyOk
          (CAT1.bind (loadAt_cat i64 s₁ 8) fun n =>
            CAT1.bind (op1_cat i64 (.sub i64) [n, imm64 1]) boxSmall_cat)
          (CAT1.bind (loadAt_cat i64 s₂ 8) fun n =>
            CAT1.bind (op1_cat i64 (.sub i64) [n, imm64 1]) boxSmall_cat) hk)
  · rcases as₂ with _ | ⟨s₂, _ | ⟨a₂, _ | _⟩⟩ <;> try cases hlen
    let g := eqOk (stringPrim rt₁ · [s₁, a₁] k₁) (stringPrim rt₂ · [s₂, a₂] k₂) parts
    refine g ["push"] ?_ fun h1 => g ["propagateMark"] ?_ fun h2 => g ["append"] ?_ fun h3 =>
      g ["Internal", "append"] ?_ fun h4 => g ["decEq"] ?_ fun h5 =>
      g ["decidableLT"] ?_ fun h6 => g ["compare"] ?_ fun h7 =>
      g ["Pos", "Raw", "get"] ?_ fun h8 => g ["Pos", "Raw", "get!"] ?_ fun h9 =>
      g ["get"] ?_ fun h10 => g ["get!"] ?_ fun h11 => g ["Internal", "get"] ?_ fun h12 =>
      g ["Pos", "Raw", "next"] ?_ fun h13 => g ["next"] ?_ fun h14 =>
      g ["Internal", "next"] ?_ fun h15 => g ["Pos", "Raw", "atEnd"] ?_ fun h16 =>
      g ["atEnd"] ?_ fun h17 => g ["Internal", "atEnd"] ?_ fun h18 =>
      g ["Pos", "Raw", "isValid"] ?_ fun h19 => ?_
    rotate_right 1
    · have hm {α : Type}
          {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20} :
          stringPrim.match_3 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15
            f16 f17 f18 f19 f20 = f20 parts := by
        unfold stringPrim.match_3
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h2 h3 h5 h6 h7 h10 h11 h14 h17
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h4 h12 h15 h18
          by_cases hp0 : p0 = "Internal"
          · subst hp0; simp only [true_and] at h4 h12 h15 h18
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h8 h9 h13 h16 h19
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h8 h9 h13 h16 h19
            by_cases hp1 : p1 = "Raw"
            · subst hp1; simp only [true_and] at h8 h9 h13 h16 h19
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [dite_hd, dite_hd2, dite_hd3]
      unfold stringPrim; dsimp only; rw [hm, hm]; exact hx rfl
    all_goals first | exact Ok.rt hk | exact Ok.mk (hk a₁ a₂)
  · rcases as₂ with _ | ⟨s₂, _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩⟩ <;> try cases hlen
    let g := eqOk (stringPrim rt₁ · [s₁, a₁, b₁] k₁) (stringPrim rt₂ · [s₂, a₂, b₂] k₂) parts
    refine g ["Pos", "Raw", "get'"] ?_ fun h1 => g ["get'"] ?_ fun h2 =>
      g ["decodeChar"] ?_ fun h3 => g ["Pos", "Raw", "next'"] ?_ fun h4 =>
      g ["Pos", "next"] ?_ fun h5 => g ["Pos", "Raw", "extract"] ?_ fun h6 =>
      g ["extract"] ?_ fun h7 => g ["Internal", "extract"] ?_ fun h8 =>
      g ["getUTF8Byte"] ?_ fun h9 => g ["getUtf8Byte"] ?_ fun h10 =>
      g ["Internal", "getUTF8Byte"] ?_ fun h11 => ?_
    rotate_right 1
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12} :
          stringPrim.match_5 (fun _ => α) parts f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 =
            f12 parts := by
        unfold stringPrim.match_5
        rcases parts with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;>
          dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        · simp only [ne_eq, List.cons.injEq, and_true] at h2 h3 h7 h9 h10
          simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h5 h8 h11
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h5
            simp only [*, dite_false, dite_true, String.reduceEq, dite_hd2]
          · by_cases hp0' : p0 = "Internal"
            · subst hp0'; simp only [true_and] at h8 h11
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_hd]
        · simp only [ne_eq, List.cons.injEq, and_true] at h1 h4 h6
          by_cases hp0 : p0 = "Pos"
          · subst hp0; simp only [true_and] at h1 h4 h6
            by_cases hp1 : p1 = "Raw"
            · subst hp1; simp only [true_and] at h1 h4 h6
              simp only [*, dite_false, dite_true, String.reduceEq]
            · simp only [*, dite_false, dite_true, String.reduceEq, dite_hd2]
          · simp only [*, dite_false, dite_hd, dite_hd2]
        · simp only [dite_hd, dite_hd2, dite_hd3]
      unfold stringPrim; dsimp only; rw [hm, hm]; exact hx rfl
    all_goals exact Ok.rt hk
  · rcases as₂ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases hlen
    exact hx hlen

public theorem byteArrayPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (byteArrayPrim rt₁ op as₁ k₁) (byteArrayPrim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (byteArrayPrim rt₁ · as₁ k₁) (byteArrayPrim rt₂ · as₂ k₂) op
  refine g "empty" ?_ fun _ => g "emptyWithCapacity" ?_ fun _ => g "mk" ?_ fun _ =>
    g "data" ?_ fun _ => g "push" ?_ fun _ => g "size" ?_ fun _ => g "usize" ?_ fun _ =>
    g "get!" ?_ fun _ => g "get" ?_ fun _ => g "uget" ?_ fun _ => g "set!" ?_ fun _ =>
    g "set" ?_ fun _ => g "uset" ?_ fun _ => g "beq" ?_ fun _ => g "decEq" ?_ fun _ =>
    g "decidableLT" ?_ fun _ => g "compare" ?_ fun _ => g "propagateMark" ?_ fun _ =>
    g "hash" ?_ fun _ => g "validateUTF8" ?_ fun _ => g "copySlice" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type}
        {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22} :
        byteArrayPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
          h15 h16 h17 h18 h19 h20 h21 h22 = h22 op as₁ := by
      unfold byteArrayPrim.match_1; simp only [*, dite_false]
    unfold byteArrayPrim; rw [hm]; exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals (apply by_len_nil; exact fun _ _ _ => Ok.lf)
  all_goals first
    | exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ (by rfl) hk)
    | exact Ok.rt hk
    | exact Ok.mk (CAT1.toAnyOk (CAT1.bind (loadAt_cat i64 _ 8) boxSmall_cat)
        (CAT1.bind (loadAt_cat i64 _ 8) boxSmall_cat) hk)
    | exact Ok.mk (CAT1.toAnyOk (loadAt_cat i64 _ 8) (loadAt_cat i64 _ 8) hk)
    | exact Ok.mk (hk _ _)

public theorem floatPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (floatPrim rt₁ op as₁ k₁) (floatPrim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (floatPrim rt₁ · as₁ k₁) (floatPrim rt₂ · as₂ k₂) op
  refine g "toBits" ?_ fun _ => g "ofBits" ?_ fun _ => g "toModel" ?_ fun _ =>
    g "ofModel" ?_ fun _ => g "ofScientific" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {as} {h1 h2 h3 h4 h5 h6 h7 h8} :
        floatPrim.match_3 (fun _ _ => α) op as h1 h2 h3 h4 h5 h6 h7 h8 =
          match as with | [a, b] => h6 op a b | [a] => h7 op a | x => h8 op x := by
      unfold floatPrim.match_3; simp only [*, dite_false]
      rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
    unfold floatPrim; rw [hm, hm]
    rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩
    · exact Ok.lf
    · rcases as₂ with _ | ⟨a₂, _ | _⟩ <;> try cases hlen
      cases floatUnCode op with | none => exact Ok.lf | some _ => exact Ok.rt hk
    · rcases as₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> try cases hlen
      cases floatBinCode op with | none => exact Ok.lf | some _ => exact Ok.rt hk
    · exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals first
    | (apply by_len_nil; exact fun _ _ _ => Ok.lf; exact Ok.rt hk)
    | (apply by_len_nil; (intro _ t _; cases t <;> exact Ok.lf); exact Ok.mk (hk _ _))

public theorem charPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (charPrim rt₁ op as₁ k₁) (charPrim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (charPrim rt₁ · as₁ k₁) (charPrim rt₂ · as₂ k₂) op
  refine g "ofNat" ?_ fun _ => g "ofNatAux" ?_ fun _ => g "utf8Size" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {h1 h2 h3 h4} :
        charPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 = h4 op as₁ := by
      unfold charPrim.match_1; simp only [*, dite_false]
    unfold charPrim; rw [hm]; exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals (apply by_len_nil; exact fun _ _ _ => Ok.lf)
  · exact Ok.rt hk
  · rename_i a₁ _ a₂ _ _ _ _ _
    exact Ok.mk (uintPrim_anyOk rt₁ rt₂ 64 "ofNat" (as₁ := [a₁]) (as₂ := [a₂]) rfl fun r₁ r₂ =>
      CAT1.toAnyOk (convW_cat 64 32 r₁) (convW_cat 64 32 r₂) hk)
  · exact Ok.rt hk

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

public theorem intPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (intPrim rt₁ op as₁ k₁) (intPrim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (intPrim rt₁ · as₁ k₁) (intPrim rt₂ · as₂ k₂) op
  refine g "ofNat" ?_ fun _ => g "natAbs" ?_ fun _ => g "add" ?_ fun _ => g "sub" ?_ fun _ =>
    g "decEq" ?_ fun _ => g "decLt" ?_ fun _ => g "decLe" ?_ fun _ => g "negSucc" ?_ fun _ =>
    g "neg" ?_ fun _ => g "decNonneg" ?_ fun _ => g "mul" ?_ fun _ => g "ediv" ?_ fun _ =>
    g "emod" ?_ fun _ => g "tdiv" ?_ fun _ => g "tmod" ?_ fun _ => g "divExact" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17} :
        intPrim.match_1 (fun _ _ => α) op as₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
          h16 h17 = h17 op as₁ := by
      unfold intPrim.match_1; simp only [*, dite_false]
    unfold intPrim; rw [hm]; exact Ok.lf
  all_goals revert hlen
  all_goals repeat (apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _)
  all_goals (apply by_len_nil; exact fun _ _ _ => Ok.lf)
  · exact Ok.mk (CAT1.toAnyOk (intNatLike_cat rt₁ _ _) (intNatLike_cat rt₂ _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (intNatLike_cat rt₁ _ _) (intNatLike_cat rt₂ _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (intAddSub_cat rt₁ _ (.add i64) _ _)
      (intAddSub_cat rt₂ _ (.add i64) _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (intAddSub_cat rt₁ _ (.sub i64) _ _)
      (intAddSub_cat rt₂ _ (.sub i64) _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (intCmp_cat rt₁ _ .eq _ _) (intCmp_cat rt₂ _ .eq _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (intCmp_cat rt₁ _ .slt _ _) (intCmp_cat rt₂ _ .slt _ _) hk)
  · exact Ok.mk (CAT1.toAnyOk (intCmp_cat rt₁ _ .sle _ _) (intCmp_cat rt₂ _ .sle _ _) hk)
  all_goals exact Ok.rt hk

private theorem int64ToInt_cat (rt a : LArg) :
    CAT1 (fun k => convW (argBitsWidth a) 64 a fun x => withJoin1 i64 k fun j => do
      let slow ← intCall rt "ofInt64" x (imm64 1) 64 fun r => pure (j r)
      let fast ← boxSmall x fun r => pure (j r)
      intFitsSmall x fun ok => pure (.jnz ok fast slow)) :=
  CAT1.bind (convW_cat (argBitsWidth a) 64 a) fun x =>
    withJoin1_cat i64 fun lbl =>
      LMTotal.bind_expr (rtCall1_total _ _ _ _ fun r =>
        LMTotal.pure (.jump lbl [i64] [r])) fun es =>
        LMTotal.bind_expr (boxSmall_total x fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ef =>
          intFitsSmall_total x fun ok => LMTotal.pure (.jnz ok ef es)

public theorem int64Prim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (int64Prim rt₁ op as₁ k₁) (int64Prim rt₂ op as₂ k₂) := by
  apply Ok.out
  let g := eqOk (int64Prim rt₁ · as₁ k₁) (int64Prim rt₂ · as₂ k₂) op
  refine g "ofNat" ?_ fun _ => g "decEq" ?_ fun _ => g "decLt" ?_ fun _ => g "decLe" ?_ fun _ =>
    g "add" ?_ fun _ => g "sub" ?_ fun _ => g "mul" ?_ fun _ => g "land" ?_ fun _ =>
    g "lor" ?_ fun _ => g "xor" ?_ fun _ => g "neg" ?_ fun _ => g "complement" ?_ fun _ =>
    g "toInt" ?_ fun _ => ?_
  rotate_right 1
  · have hm {α : Type} {as} {h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14} :
        int64Prim.match_1 (fun _ _ => α) op as h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 =
          h14 op as := by
      unfold int64Prim.match_1; simp only [*, dite_false]
    unfold int64Prim; rw [hm, hm]; exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ hlen hk)
  all_goals try exact Ok.mk (uintPrim_anyOk rt₁ rt₂ 64 _ hlen hk)
  all_goals revert hlen
  all_goals repeat
    (apply by_len_step'; exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ (by rfl) hk); intro _ _ _ _)
  all_goals
    apply by_len_nil'
    exact fun h => Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ (by simp only [List.length_cons, h]) hk)
  all_goals first
    | exact Ok.mk (CAT1.toAnyOk (uintOfNat_cat rt₁ 64 _) (uintOfNat_cat rt₂ 64 _) hk)
    | exact Ok.mk (CAT1.toAnyOk (int64ToInt_cat rt₁ _) (int64ToInt_cat rt₂ _) hk)
    | exact Ok.mk (CAT1.toAnyOk (uintCmp_cat _ 64 _ _) (uintCmp_cat _ 64 _ _) hk)

private theorem objTagNat_cat (x : LArg) : CAT1 (objTagNat x) := by
  conv => arg 1; ext k; unfold objTagNat
  exact CAT1.bind (isScalarObj_cat x) fun s =>
    withJoin1_cat i64 fun lbl =>
      LMTotal.bind_expr
        (loadAt_total i8 x 7 fun t => convW_total 8 64 t fun t64 =>
          boxSmall_total t64 fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
        LMTotal.pure (.jnz s (.jump lbl [i64] [x]) ee)

public theorem externPrim_anyOk (rt₁ rt₂ : LArg) (name : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (externPrim rt₁ name as₁ k₁) (externPrim rt₂ name as₂ k₂) := by
  apply Ok.out; unfold externPrim
  generalize splitDot name = sp
  rcases sp with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, ps⟩⟩⟩⟩
  · exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ hlen hk)
  · by_cases h0 : p0 = "String"; · subst h0; exact Ok.mk (stringPrim_anyOk rt₁ rt₂ [] hlen hk)
    by_cases h1 : p0 = "getObjTagNat"
    · subst h1; rcases as₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩
      · exact Ok.lf
      · rcases as₂ with _ | ⟨a₂, _ | _⟩ <;> try cases hlen
        exact Ok.mk (CAT1.toAnyOk (objTagNat_cat a₁) (objTagNat_cat a₂) hk)
      · rcases as₂ with _ | ⟨_, _ | ⟨b₂, _ | _⟩⟩ <;> try cases hlen
        exact Ok.mk (CAT1.toAnyOk (objTagNat_cat b₁) (objTagNat_cat b₂) hk)
      · exact Ok.lf
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f13 [p0] := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        simp only [*, dite_false, dite_hd]
      rw [hm, hm]; exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ hlen hk)
  · by_cases h0 : p0 = "Nat"; · subst h0; exact Ok.mk (natPrim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases h1 : p0 = "Array"; · subst h1; exact Ok.mk (arrayPrim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases h2 : p0 = "String"; · subst h2; exact Ok.mk (stringPrim_anyOk rt₁ rt₂ [p1] hlen hk)
    by_cases h3 : p0 = "ByteArray"; · subst h3; exact Ok.mk (byteArrayPrim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases h4 : p0 = "Float"; · subst h4; exact Ok.mk (floatPrim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases h5 : p0 = "Char"; · subst h5; exact Ok.mk (charPrim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases h6 : p0 = "Int"; · subst h6; exact Ok.mk (intPrim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases h7 : p0 = "Int64"; · subst h7; exact Ok.mk (int64Prim_anyOk rt₁ rt₂ p1 hlen hk)
    by_cases hoob : p0 = "outOfBounds" ∧ p1 = "_redArg"
    · rcases hoob with ⟨rfl, rfl⟩
      revert hlen; apply by_len_step; exact fun _ => Ok.lf; intro _ _ _ _
      apply by_len_nil; exact fun _ _ _ => Ok.lf; exact Ok.rt hk
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0, p1] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f12 p0 p1 := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        by_cases h8 : p0 = "outOfBounds"
        · subst h8; simp only [true_and] at hoob
          simp only [*, dite_false, dite_true, String.reduceEq]
        · simp only [*, dite_false, dite_f2, dite_f2r]
      rw [hm, hm]
      cases uintWidth? p0 with
      | none => exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ hlen hk)
      | some w => exact Ok.mk (uintPrim_anyOk rt₁ rt₂ w p1 hlen hk)
  · by_cases h0 : p0 = "String"; · subst h0; exact Ok.mk (stringPrim_anyOk rt₁ rt₂ [p1, p2] hlen hk)
    by_cases hsys : p0 = "System" ∧ p1 = "Platform" ∧ p2 = "getNumBits"
    · rcases hsys with ⟨rfl, rfl, rfl⟩; exact Ok.mk (hk (imm64 (2 * 64 + 1)) (imm64 (2 * 64 + 1)))
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) [p0, p1, p2] f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 =
            f13 [p0, p1, p2] := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        by_cases h1 : p0 = "System"
        · subst h1; simp only [true_and] at hsys
          by_cases h2 : p1 = "Platform"
          · subst h2; simp only [true_and] at hsys
            simp only [*, dite_false, dite_true, String.reduceEq]
          · simp only [*, dite_false, dite_true, String.reduceEq]
        · simp only [*, dite_false, dite_hd, dite_hd2]
      rw [hm, hm]; exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ hlen hk)
  · by_cases h0 : p0 = "String"; · subst h0; exact Ok.mk (stringPrim_anyOk rt₁ rt₂ _ hlen hk)
    · have hm {α : Type} {f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13} :
          externPrim.match_5 (fun _ => α) (p0 :: p1 :: p2 :: p3 :: ps) f1 f2 f3 f4 f5 f6 f7 f8 f9
            f10 f11 f12 f13 = f13 (p0 :: p1 :: p2 :: p3 :: ps) := by
        unfold externPrim.match_5; dsimp only [call1._sparseCasesOn_1, call1._sparseCasesOn_2]
        simp only [*, dite_false, dite_hd, dite_hd2, dite_hd3]
      rw [hm, hm]; exact Ok.mk (runExtPrim_anyOk rt₁ rt₂ _ hlen hk)

/-! ## `LCtxSameTypes`, `lowerVal_anyOk`, `lowerCases_anyOk`, and `lowerCode_sameTypes_ok` -/

/-- Two `LCtx`s sharing identical function metadata and variable / join-point `LcTy` shapes. -/
@[expose] public def LCtxSameTypes (c₁ c₂ : LCtx) : Prop :=
  c₁.fn = c₂.fn ∧ c₁.retTy = c₂.retTy ∧ c₁.params = c₂.params ∧
  c₁.loop?.isSome = c₂.loop?.isSome ∧
  (∀ x a₁ t, c₁.vars.lookup x = some (a₁, t) → ∃ a₂, c₂.vars.lookup x = some (a₂, t)) ∧
  (∀ j l₁ ts, c₁.jps.lookup j = some (l₁, ts) → ∃ l₂, c₂.jps.lookup j = some (l₂, ts))

public theorem LCtxSameTypes.bind (x : Nat) (ty : LcTy) (r₁ r₂ : LArg) {c₁ c₂ : LCtx}
    (h : LCtxSameTypes c₁ c₂) : LCtxSameTypes (c₁.bind x r₁ ty) (c₂.bind x r₂ ty) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   fun z a₁ t hz => by
    dsimp only [LCtx.bind, List.lookup] at hz ⊢
    cases hzx : z == x
    · simp only [hzx] at hz ⊢; exact h.2.2.2.2.1 z a₁ t hz
    · simp only [hzx, Option.some.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨_, rfl⟩; exact ⟨r₂, rfl⟩,
   h.2.2.2.2.2⟩

public theorem LCtxSameTypes.bindAll :
    ∀ (ps : List LcParam) {as₁ as₂ : List LArg} {c₁ c₂ : LCtx},
      as₁.length = ps.length → as₂.length = ps.length →
      LCtxSameTypes c₁ c₂ → LCtxSameTypes (c₁.bindAll ps as₁) (c₂.bindAll ps as₂)
  | [], [], [], _, _, _, _, h => h
  | p :: ps, a₁ :: as₁, a₂ :: as₂, _, _, h1, h2, h => by
    dsimp only [LCtx.bindAll, List.zip_cons_cons, List.foldl_cons]
    exact LCtxSameTypes.bindAll ps (Nat.succ.inj h1) (Nat.succ.inj h2) (h.bind p.id p.ty a₁ a₂)
  | [], _ :: _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, h, _
  | _ :: _, [], _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _ => by cases h

private theorem lmBind_anyOk {α : Type} {m₁ m₂ : LM α} {f₁ f₂ : α → LM LExpr} {P : α → α → Prop}
    (hm : ∀ {n₁ a₁ s₁}, m₁.run n₁ = .ok (a₁, s₁) →
      ∀ n₂, ∃ a₂, m₂.run n₂ = .ok (a₂, n₂) ∧ P a₁ a₂)
    (hf : ∀ {a₁ a₂}, P a₁ a₂ → LMAnyOk (f₁ a₁) (f₂ a₂)) :
    LMAnyOk (m₁ >>= f₁) (m₂ >>= f₂) := fun {_ _ _} h n₂ => by
  rw [lm_bind_run] at h; rcases h with ⟨a₁, _, ha₁, h1⟩
  obtain ⟨a₂, ha₂, hp⟩ := hm ha₁ n₂
  obtain ⟨e₂, n₂', h2⟩ := hf hp h1 n₂
  exact ⟨e₂, n₂', by rw [lm_bind_run]; exact ⟨a₂, n₂, ha₂, h2⟩⟩

private theorem cvar_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {n₁ : Nat} {p₁ : LArg × LcTy} {s₁ : Nat} (h : (c₁.var x).run n₁ = .ok (p₁, s₁)) :
    ∀ n₂, ∃ a₂, (c₂.var x).run n₂ = .ok ((a₂, p₁.2), n₂) := by
  dsimp only [LCtx.var] at h
  cases hlu₁ : c₁.vars.lookup x with
  | none => rw [hlu₁] at h; cases h
  | some p =>
    rw [hlu₁, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
    obtain ⟨a₂, hlu₂⟩ := hc.2.2.2.2.1 x p.1 p.2 hlu₁
    exact fun n₂ => ⟨a₂, by dsimp [LCtx.var]; rw [hlu₂]; rfl⟩

private theorem cvar_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {f₁ f₂ : LArg × LcTy → LM LExpr}
    (hf : ∀ a₁ a₂ t, LMAnyOk (f₁ (a₁, t)) (f₂ (a₂, t))) :
    LMAnyOk (c₁.var x >>= f₁) (c₂.var x >>= f₂) :=
  lmBind_anyOk (P := fun p₁ p₂ => p₁.2 = p₂.2)
    (fun h n₂ => let ⟨a₂, h2⟩ := cvar_ok_pair hc x h n₂; ⟨(a₂, _), h2, rfl⟩)
    (fun {p₁ p₂} h => by rcases p₁ with ⟨_, t⟩; rcases p₂ with ⟨_, _⟩; cases h; exact hf _ _ t)

private theorem argAt_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg) (t : LcTy)
    {n₁ : Nat} {r₁ : LArg} {s₁ : Nat} (h : (argAt c₁ a t).run n₁ = .ok (r₁, s₁)) :
    ∀ n₂, ∃ r₂, (argAt c₂ a t).run n₂ = .ok (r₂, n₂) := by
  cases a with
  | erased => exact fun n₂ => ⟨_, rfl⟩
  | var x =>
    dsimp only [argAt] at h; rw [lm_bind_run] at h; rcases h with ⟨⟨v₁, vt⟩, _, hv₁, h1⟩
    by_cases hw : (vt.width == t.width) = true
    · exact fun n₂ => let ⟨v₂, hv₂⟩ := cvar_ok_pair hc x hv₁ n₂
        ⟨v₂, by dsimp only [argAt]; rw [lm_bind_run]; exact ⟨(v₂, vt), n₂, hv₂, by simp [hw]; rfl⟩⟩
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h1; cases h1

private theorem argOwn_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg)
    {n₁ : Nat} {r₁ : LArg} {s₁ : Nat} (h : (argOwn c₁ a).run n₁ = .ok (r₁, s₁)) :
    ∀ n₂, ∃ r₂, (argOwn c₂ a).run n₂ = .ok (r₂, n₂) := by
  cases a with
  | erased => exact fun n₂ => ⟨_, rfl⟩
  | var x =>
    dsimp only [argOwn] at h; rw [lm_bind_run] at h; rcases h with ⟨⟨v₁, vt⟩, _, hv₁, _⟩
    exact fun n₂ => let ⟨v₂, hv₂⟩ := cvar_ok_pair hc x hv₁ n₂
      ⟨v₂, by dsimp only [argOwn]; rw [lm_bind_run]; exact ⟨(v₂, vt), n₂, hv₂, rfl⟩⟩

private theorem mapM_ok_pair {α β : Type} {f₁ f₂ : α → LM β}
    (hf : ∀ a {n₁ r₁ s₁}, (f₁ a).run n₁ = .ok (r₁, s₁) →
      ∀ n₂, ∃ r₂, (f₂ a).run n₂ = .ok (r₂, n₂)) :
    ∀ (xs : List α) {n₁ rs₁ s₁}, (xs.mapM f₁).run n₁ = .ok (rs₁, s₁) →
      ∀ n₂, ∃ rs₂, (xs.mapM f₂).run n₂ = .ok (rs₂, n₂) ∧ rs₁.length = rs₂.length
  | [], _, _, _, h => by
    simp only [List.mapM_nil, lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; exact fun _ => ⟨[], rfl, rfl⟩
  | a :: xs, _, _, _, h => by
    simp only [List.mapM_cons] at h
    rw [lm_bind_run] at h; rcases h with ⟨r₁, _, hr₁, h1⟩
    rw [lm_bind_run] at h1; rcases h1 with ⟨tl₁, _, htl₁, hp⟩
    rw [lm_pure_run, Except.ok.injEq, Prod.mk.injEq] at hp; rcases hp with ⟨rfl, _⟩
    intro n₂
    obtain ⟨r₂, hr₂⟩ := hf a hr₁ n₂
    obtain ⟨tl₂, htl₂, hlen⟩ := mapM_ok_pair hf xs htl₁ n₂
    refine ⟨r₂ :: tl₂, ?_, congrArg (· + 1) hlen⟩
    simp only [List.mapM_cons]; rw [lm_bind_run]; refine ⟨r₂, n₂, hr₂, ?_⟩
    rw [lm_bind_run]; exact ⟨tl₂, n₂, htl₂, rfl⟩

private theorem pure_anyOk {e₁ e₂ : LExpr} : LMAnyOk (pure e₁) (pure e₂) :=
  fun _ n₂ => ⟨e₂, n₂, rfl⟩

private theorem argAt_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg) (t : LcTy)
    {f₁ f₂ : LArg → LM LExpr} (hf : ∀ r₁ r₂, LMAnyOk (f₁ r₁) (f₂ r₂)) :
    LMAnyOk (argAt c₁ a t >>= f₁) (argAt c₂ a t >>= f₂) :=
  lmBind_anyOk (P := fun _ _ => True)
    (fun h n₂ => let ⟨r₂, hr₂⟩ := argAt_ok_pair hc a t h n₂; ⟨r₂, hr₂, trivial⟩) fun _ => hf _ _

private theorem spillExtras_cat (rt : LArg) :
    ∀ (i : Nat) (args : List (LArg × Ty)), CAT0 (spillExtras rt i args)
  | _, [] => by
    conv => arg 1; ext k; unfold spillExtras
    exact CAT0.id
  | i, (a, t) :: rest => by
    conv => arg 1; ext k; unfold spillExtras
    exact CAT0.comp (storeAt_cat t a rt (extraSlotOff i)) (spillExtras_cat rt (i + 1) rest)

private theorem callFn_anyOk (rt₁ rt₂ : LArg) (sym : Sym)
    {args₁ args₂ : List (LArg × Ty)} (hlen : args₁.length = args₂.length) (ret : Ty)
    {k₁ k₂ : LArg → LM LExpr} (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (callFn rt₁ sym args₁ ret k₁) (callFn rt₂ sym args₂ ret k₂) := by
  unfold callFn; rw [← hlen]
  by_cases hgt : args₁.length > regArgs + rtMaxExtraSlots
  · simp only [hgt, ↓reduceIte]; exact LMAnyOk.lfail _ _
  · simp only [hgt, ↓reduceIte]
    have hc (rt : LArg) (args : List (LArg × Ty)) :
        CAT1 (fun k => spillExtras rt 0 (args.drop regArgs) <|
          call1 sym (i64 :: (args.take regArgs).map (·.2)) ret
            (rt :: (args.take regArgs).map (·.1)) k) :=
      ⟨fun k n e n' h =>
        let ⟨m, eg, m', hg⟩ := (spillExtras_cat rt 0 (args.drop regArgs)).1 _ n e n' h
        (call1_cat sym _ ret _).1 k m eg m' hg,
       fun hk' => (spillExtras_cat rt 0 (args.drop regArgs)).2 ((call1_cat sym _ ret _).2 hk')⟩
    exact CAT1.toAnyOk (hc rt₁ args₁) (hc rt₂ args₂) hk

private theorem readOnceCell_cat (rt : LArg) (slot : Nat)
    {build : (LArg → LM LExpr) → LM LExpr} (hb : CPS1Total build) :
    CAT1 (readOnceCell rt slot build) := by
  conv => arg 1; ext k; unfold readOnceCell
  exact CAT1.bind (loadAt_cat i64 rt (globalSlotOff slot)) fun g =>
    withJoin1_cat i64 fun lbl => LMTotal.bind_expr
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
  conv => arg 1; ext k; unfold lowerReuse
  refine CAT1.bind (isScalarObj_cat x) fun s =>
    CAT1.bind0 (withJoin1_cat i64 fun lbl => ?_) (fun p => storeFields_cat p 8 vs)
  have hfr : LMTotal (allocObj c.rt ci.byteSize ci.header fun p => pure (.jump lbl [i64] [p])) :=
    allocObj_total c.rt ci.byteSize ci.header fun p => LMTotal.pure (.jump lbl [i64] [p])
  cases upd <;> exact LMTotal.bind_expr hfr fun ef =>
    LMTotal.bind_expr
      (by first
        | exact LMTotal.pure (.jump lbl [i64] [x])
        | exact storeAt_total i8 _ x 7 (LMTotal.pure (.jump lbl [i64] [x])))
      fun ek => LMTotal.pure (.jnz s ef ek)

public theorem lowerVal_anyOk (env : LEnv) {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂)
    (ty : LcTy) (v : LcVal) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (lowerVal env c₁ ty v k₁) (lowerVal env c₂ ty v k₂) :=
  match v with
  | .lit l =>
    match l with
    | .nat n => fun h => by
      dsimp only [lowerVal] at h ⊢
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
    cvar_anyOk hc f fun _ _ _ =>
      lmBind_anyOk (mapM_ok_pair (argOwn_ok_pair hc) as) fun hlen =>
        callFn_anyOk c₁.rt c₂.rt _ (by simp [hlen]) i64 hk
  | .ctor ci as => fun h => by
    dsimp only [lowerVal] at h ⊢
    cases hsc : ci.isScalar <;> simp only [hsc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · exact lmBind_anyOk (mapM_ok_pair (fun a => argAt_ok_pair hc a .tobject) as)
        (fun {vs₁ vs₂} _ => CAT1.toAnyOk
          (CAT1.bind0 (allocObj_cat c₁.rt ci.byteSize _) fun p => storeFields_cat p 8 vs₁)
          (CAT1.bind0 (allocObj_cat c₂.rt ci.byteSize _) fun p => storeFields_cat p 8 vs₂) hk) h
    · exact hk _ _ h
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
    · exact lmBind_anyOk (mapM_ok_pair (argOwn_ok_pair hc) as)
        (fun hlen => externPrim_anyOk c₁.rt c₂.rt f hlen hk) h
    · rename_i d; dsimp only at h ⊢
      cases h0 : (d.params.isEmpty && !d.retTy.isScalar) <;>
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · cases har : (as.length != d.params.length) <;>
          simp only [har, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact lmBind_anyOk (mapM_ok_pair (fun (a, (p : LcParam)) {_ _ _} ha n₂ => by
              rw [lm_bind_run] at ha; rcases ha with ⟨v₁, _, hv₁, _⟩
              obtain ⟨v₂, hv₂⟩ := argAt_ok_pair hc a p.ty hv₁ n₂
              exact ⟨(v₂, p.ty.toTTy), by rw [lm_bind_run]; exact ⟨v₂, n₂, hv₂, rfl⟩⟩)
            (as.zip d.params)) (fun hlen => callFn_anyOk c₁.rt c₂.rt (mangleLc f) hlen d.retTy.toTTy
              fun r₁ r₂ => CAT1.toAnyOk (convW_cat d.retTy.width ty.width r₁)
                (convW_cat d.retTy.width ty.width r₂) hk) h
        · cases h
      · cases hg : env.globals.lookup f <;> rw [hg] at h
        · cases h
        · rename_i slot
          have hrc (rt : LArg) : CAT1 (readConst rt (mangleLc f) slot) := by
            conv => arg 1; ext k; unfold readConst
            exact readOnceCell_cat rt slot (call1_total _ [i64] i64 [rt])
          exact CAT1.toAnyOk (hrc c₁.rt) (hrc c₂.rt) hk h
  | .pap f as => fun h => by
    dsimp only [lowerVal, lowerPap] at h ⊢
    cases hfid : env.funIds.lookup f <;> rw [hfid] at h
    · cases h
    · rename_i fid
      cases hd : env.decls.lookup f <;> rw [hd] at h
      · cases h
      · rename_i d; dsimp only at h ⊢
        have hp (rt : LArg) (vs : List LArg) : CAT1 (fun k =>
            allocObj rt (24 + 8 * as.length)
              (1 + (24 + 8 * as.length) * 2 ^ 32 + closureTag * 2 ^ 56) fun p =>
              storeAt i64 (imm64 fid) p 8 <|
              storeAt i32 (imm 32 (d.params.length + as.length * 65536)) p 16 <|
              storeAt i32 (imm 32 0) p 20 <| storeFields p 24 vs (k p)) :=
          CAT1.bind0 (allocObj_cat rt _ _) fun p =>
            CAT0.comp (storeAt_cat i64 _ p 8) (CAT0.comp (storeAt_cat i32 _ p 16)
              (CAT0.comp (storeAt_cat i32 _ p 20) (storeFields_cat p 24 vs)))
        exact lmBind_anyOk (mapM_ok_pair (argOwn_ok_pair hc) as)
          (fun {vs₁ vs₂} _ => CAT1.toAnyOk (hp c₁.rt vs₁) (hp c₂.rt vs₂) hk) h
  | .reset n x =>
    cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (lowerReset_cat c₁ n xa₁) (lowerReset_cat c₂ n xa₂) hk
  | .reuse x ci upd as =>
    lmBind_anyOk (mapM_ok_pair (fun a => argAt_ok_pair hc a .tobject) as)
      fun {vs₁ vs₂} _ => cvar_anyOk hc x fun xa₁ xa₂ _ =>
        CAT1.toAnyOk (lowerReuse_cat c₁ xa₁ ci upd vs₁) (lowerReuse_cat c₂ xa₂ ci upd vs₂) hk
  | .box t x =>
    match t with
    | .uint64 | .usize | .float =>
      cvar_anyOk hc x fun xa₁ xa₂ _ => CAT1.toAnyOk (boxU64_cat c₁.rt xa₁) (boxU64_cat c₂.rt xa₂) hk
    | .uint8 | .uint16 | .uint32 =>
      cvar_anyOk hc x fun xa₁ xa₂ _ =>
        CAT1.toAnyOk (CAT1.bind (convW_cat _ 64 xa₁) boxSmall_cat)
          (CAT1.bind (convW_cat _ 64 xa₂) boxSmall_cat) hk
    | .object | .tobject | .tagged | .erased | .void => cvar_anyOk hc x fun xa₁ xa₂ _ => hk xa₁ xa₂
  | .unbox x =>
    match ty with
    | .uint64 | .usize | .float =>
      cvar_anyOk hc x fun xa₁ xa₂ _ => CAT1.toAnyOk (loadAt_cat i64 xa₁ 8) (loadAt_cat i64 xa₂ 8) hk
    | .object | .tobject | .tagged | .erased | .void | .uint8 | .uint16 | .uint32 =>
      cvar_anyOk hc x fun xa₁ xa₂ _ => CAT1.toAnyOk
        (CAT1.bind (op1_cat i64 (.lshr i64) [xa₁, imm64 1]) (convW_cat 64 _))
        (CAT1.bind (op1_cat i64 (.lshr i64) [xa₂, imm64 1]) (convW_cat 64 _)) hk
  | .isShared x =>
    cvar_anyOk hc x fun xa₁ xa₂ _ => CAT1.toAnyOk
      (CAT1.bind (loadAt_cat i32 xa₁ 0) fun rc =>
        CAT1.bind (op1_cat .bool (.cmp .ne i32) [rc, imm 32 1]) boolToU8_cat)
      (CAT1.bind (loadAt_cat i32 xa₂ 0) fun rc =>
        CAT1.bind (op1_cat .bool (.cmp .ne i32) [rc, imm 32 1]) boolToU8_cat) hk

/-- Pairwise `LMAnyOk` across `cases` alternatives. -/
@[expose] public def AltsAnyOk : List (LcPat × LM LExpr) → List (LcPat × LM LExpr) → Prop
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
  | [], [], _ => pure_anyOk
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

public theorem lowerCases_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {alts₁ alts₂ : List (LcPat × LM LExpr)} (halts : AltsAnyOk alts₁ alts₂) :
    LMAnyOk (lowerCases c₁ x alts₁) (lowerCases c₂ x alts₂) := fun {_ _ _} h => by
  rw [lowerCases_eq] at h; rw [lowerCases_eq]
  refine (cvar_anyOk hc x fun xa₁ xa₂ xt {_ _ _} hbody => ?_) h
  have hsort := AltsAnyOk.append (halts.filter isCtorPat) (halts.filter fun p => !isCtorPat p)
  rcases h1 : (alts₁.filter fun p => isCtorPat p.1) ++ (alts₁.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₁, a₁⟩, _ | ⟨b₁, r₁⟩⟩ <;>
  rcases h2 : (alts₂.filter fun p => isCtorPat p.1) ++ (alts₂.filter fun p => !isCtorPat p.1) with
    _ | ⟨⟨p₂, a₂⟩, _ | ⟨b₂, r₂⟩⟩ <;>
  rw [h1, h2] at hsort <;> rw [h1] at hbody <;> try exact False.elim hsort
  · exact pure_anyOk hbody
  · exact hsort.2.1 hbody
  · exact False.elim hsort.2.2
  · exact False.elim hsort.2.2
  · dsimp only [lowerCasesBody] at hbody ⊢
    cases hs : xt.isScalar <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
    · cases ho : (xt == .object) <;> simp only [ho, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
      · cases htg : (xt == .tagged) <;> simp only [htg, Bool.false_eq_true, ↓reduceIte] at hbody ⊢
        · have hc_sc (xa : LArg) : CAT1 (fun k => isScalarObj xa fun s =>
              withJoin1 i64 k fun j => do
                let ptr ← loadAt i8 xa 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
                let sc ← lshr64 xa (imm64 1) fun t => pure (j t)
                pure (.jnz s sc ptr)) :=
            CAT1.bind (isScalarObj_cat xa) fun s => withJoin1_cat i64 fun lbl =>
              LMTotal.bind_expr (loadAt_total i8 xa 7 fun t8 => convW_total 8 64 t8 fun t =>
                LMTotal.pure (.jump lbl [i64] [t])) fun ep =>
              LMTotal.bind_expr (op1_total i64 _ _ fun t => LMTotal.pure (.jump lbl [i64] [t]))
                fun es => LMTotal.pure (.jnz s es ep)
          exact CAT1.toAnyOk (hc_sc xa₁) (hc_sc xa₂)
            (fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 64 hsort) hbody
        · exact CAT1.toAnyOk (op1_cat i64 (.lshr i64) [xa₁, imm64 1])
            (op1_cat i64 (.lshr i64) [xa₂, imm64 1])
            (fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 64 hsort) hbody
      · exact CAT1.toAnyOk (loadAt_cat i8 xa₁ 7) (loadAt_cat i8 xa₂ 7)
          (fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 8 hsort) hbody
    · exact dispatchAlts_anyOk xa₁ xa₂ xt.width hsort hbody

mutual
/-- Compile-time `.ok` transfer of `lowerCode` across any two `LCtxSameTypes` contexts. -/
public theorem lowerCode_sameTypes_ok (env : LEnv) :
    ∀ (code : LcCode) {c₁ c₂ : LCtx},
      LCtxSameTypes c₁ c₂ → LMAnyOk (lowerCode env c₁ code) (lowerCode env c₂ code)
  | .let_ x ty v k, c₁, c₂, hc => fun h => by
    conv at h => lhs; arg 1; dsimp only [lowerCode]
    conv => ext n₂; arg 1; ext e₂; arg 1; ext n₂'; lhs; arg 1; dsimp only [lowerCode]
    have hval : LMAnyOk _ _ := lowerVal_anyOk env hc ty v fun r₁ r₂ =>
      lowerCode_sameTypes_ok env k (hc.bind x ty r₁ r₂)
    cases v with
    | fap f as =>
      unfold selfTailJump? at h ⊢; rw [hc.1, hc.2.2.1] at h
      have hls := hc.2.2.2.1
      cases hl₁ : c₁.loop? <;> cases hl₂ : c₂.loop? <;>
        simp only [hl₁, hl₂] at hls h ⊢ <;> try cases hls
      · exact hval h
      · cases his : isSelfTail c₂.fn c₂.params.length (.let_ x ty (.fap f as) k) <;>
          simp only [his, Bool.false_eq_true, ↓reduceIte] at h ⊢
        · exact hval h
        · exact lmBind_anyOk (mapM_ok_pair (fun p => argAt_ok_pair hc p.1 p.2) (as.zip c₂.params))
            (fun _ => pure_anyOk) h
    | _ => dsimp only [selfTailJump?] at h ⊢; exact hval h
  | .jp j ps b k, c₁, c₂, hc => fun h n₂ => by
    conv at h => lhs; arg 1; dsimp only [lowerCode]
    conv => arg 1; ext e₂; arg 1; ext n₂'; lhs; arg 1; dsimp only [lowerCode]
    let ts := ps.map (·.ty.toTTy)
    have hpvs_eq : (ps.mapM fun p => freshVar p.ty.toTTy) = ts.mapM freshVar := by
      dsimp only [ts]; clear h
      induction ps with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.mapM_cons, ih]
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
        dsimp only [List.lookup] at hj ⊢; cases hjj : j₀ == j
        · simp only [hjj] at hj ⊢; exact hc.2.2.2.2.2 j₀ l₁ ts₀ hj
        · simp only [hjj, Option.some.injEq, Prod.mk.injEq] at hj; exact ⟨n₂, by rw [hj.2]⟩⟩
    have hlen (m) : ((mkFreshVars ts m).map vArg).length = ps.length := by
      rw [List.length_map, mkFreshVars_length]; simp [ts]
    obtain ⟨eb₂, q₂, heb₂⟩ := lowerCode_sameTypes_ok env b
      (hc'.bindAll ps (hlen s₁) (hlen (n₂ + 1))) heb₁ (n₂ + 1 + ts.length)
    obtain ⟨ek₂, r₂, hek₂⟩ := lowerCode_sameTypes_ok env k hc' hek₁ q₂
    refine ⟨.group [(n₂, mkFreshVars ts (n₂ + 1), eb₂)] ek₂, r₂, ?_⟩
    rw [lm_bind_run]; refine ⟨n₂, n₂ + 1, rfl, ?_⟩
    rw [lm_bind_run]; refine ⟨mkFreshVars ts (n₂ + 1), n₂ + 1 + ts.length,
      by rw [hpvs_eq]; exact mapM_freshVar_run ts (n₂ + 1), ?_⟩
    rw [lm_bind_run]; exact ⟨eb₂, q₂, heb₂, by rw [lm_bind_run]; exact ⟨ek₂, r₂, hek₂, rfl⟩⟩
  | .jmp j as, c₁, c₂, hc => fun h n₂ => by
    dsimp only [lowerCode] at h ⊢
    cases hj₁ : c₁.jps.lookup j with
    | none => rw [hj₁] at h; cases h
    | some p =>
      rcases p with ⟨lbl₁, ts⟩; rw [hj₁] at h; dsimp only at h
      obtain ⟨lbl₂, hj₂⟩ := hc.2.2.2.2.2 j lbl₁ ts hj₁; rw [hj₂]; dsimp only
      cases hlen_ok : (as.length != ts.length) <;>
        simp only [hlen_ok, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact lmBind_anyOk (mapM_ok_pair (fun p => argAt_ok_pair hc p.1 p.2) (as.zip ts))
          (fun _ => pure_anyOk) h n₂
      · cases h
  | .cases x alts, c₁, c₂, hc => lowerCases_anyOk hc x (lowerAlts_sameTypes_ok env alts hc)
  | .ret a, c₁, c₂, hc => fun h n₂ => by
    dsimp only [lowerCode] at h ⊢; rw [hc.2.1] at h
    exact argAt_anyOk hc a c₂.retTy (fun _ _ => pure_anyOk) h n₂
  | .unreach, _, _, _ => fun _ n₂ => ⟨_, n₂, rfl⟩
  | .oset x i y k, c₁, c₂, hc =>
    cvar_anyOk hc x fun xa₁ xa₂ _ => argAt_anyOk hc y .tobject fun ya₁ ya₂ =>
      CAT0.toAnyOk (storeAt_cat i64 ya₁ xa₁ (8 + 8 * i))
        (storeAt_cat i64 ya₂ xa₂ (8 + 8 * i)) (lowerCode_sameTypes_ok env k hc)
  | .uset x i y k, c₁, c₂, hc =>
    cvar_anyOk hc y fun ya₁ ya₂ _ => cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (storeAt_cat i64 ya₁ xa₁ (8 + 8 * i))
        (storeAt_cat i64 ya₂ xa₂ (8 + 8 * i)) (lowerCode_sameTypes_ok env k hc)
  | .sset x n o y t k, c₁, c₂, hc =>
    argAt_anyOk hc (.var y) t fun ya₁ ya₂ => cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (storeAt_cat t.toTTy ya₁ xa₁ (8 + 8 * n + o))
        (storeAt_cat t.toTTy ya₂ xa₂ (8 + 8 * n + o)) (lowerCode_sameTypes_ok env k hc)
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
