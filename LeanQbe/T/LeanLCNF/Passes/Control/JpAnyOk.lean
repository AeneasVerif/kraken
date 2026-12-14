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

/-! ## Unary `OkShape` / `OptShape` & Zero-Rewrite `LMAnyOk` Combinators -/
private abbrev PrimFn := LArg → List LArg → (LArg → LM LExpr) → LM LExpr
private abbrev OptPrimFn := LArg → List LArg → (LArg → LM LExpr) → Option (LM LExpr)
private theorem cat1_of_eq {F G : (LArg → LM LExpr) → LM LExpr}
    (hG : CAT1 G) (heq : ∀ k, F k = G k := by intro _; rfl) : CAT1 F := (funext heq) ▸ hG
private theorem lmBind_mp {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : (m >>= f).run n = .ok r) : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r := by
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind] at h
  cases hm : m.run n with
  | error e => rw [show m n = .error e from hm] at h; cases h
  | ok p => rw [show m n = .ok p from hm] at h; exact ⟨p.1, p.2, rfl, h⟩
private theorem lmBind_mpr {α β : Type} {m : LM α} {f : α → LM β} {n : Nat} {r : β × Nat}
    (h : ∃ a n₁, m.run n = .ok (a, n₁) ∧ (f a).run n₁ = .ok r) : (m >>= f).run n = .ok r := by
  obtain ⟨a, n₁, hm, hf⟩ := h
  dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
  rw [show m n = .ok (a, n₁) from hm]; exact hf
private theorem ite_bool_anyOk {b : Bool} {t₁ t₂ e₁ e₂ : LM LExpr} (ht : LMAnyOk t₁ t₂)
    (he : LMAnyOk e₁ e₂) : LMAnyOk (if b then t₁ else e₁) (if b then t₂ else e₂) := by
  cases b with | true => exact ht | false => exact he
private theorem ite_prop_anyOk {P : Prop} [Decidable P] {t₁ t₂ e₁ e₂ : LM LExpr}
    (ht : LMAnyOk t₁ t₂) (he : LMAnyOk e₁ e₂) :
    LMAnyOk (if P then t₁ else e₁) (if P then t₂ else e₂) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]; exact ht
  · rw [ite_eq_right h, ite_eq_right h]; exact he
private theorem len1_eq {α : Type} {xs : List α} (h : xs.length = 1) : ∃ a, xs = [a] := by
  rcases xs with _ | ⟨a, _ | _⟩ <;> first | exact ⟨a, rfl⟩ | cases h
private theorem len2_eq {α : Type} {xs : List α} (h : xs.length = 2) : ∃ a b, xs = [a, b] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> first | exact ⟨a, b, rfl⟩ | cases h
private theorem len3_eq {α : Type} {xs : List α} (h : xs.length = 3) : ∃ a b c, xs = [a, b, c] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> first | exact ⟨a, b, c, rfl⟩ | cases h
private def OkShape (B : PrimFn) : Prop :=
  ∀ len, (∀ rt as k, as.length = len → ∀ n e n', (B rt as k).run n = .ok (e, n') → False) ∨
         (∀ rt as, as.length = len → CAT1 (B rt as))
private def OptShape (F : OptPrimFn) : Prop :=
  ∀ len, (∀ rt as k, as.length = len → F rt as k = none) ∨
         (∀ rt as, as.length = len → ∃ G : (LArg → LM LExpr) → LM LExpr,
           (∀ k, F rt as k = some (G k)) ∧ CAT1 G)
private theorem OkShape.toAnyOk {B : PrimFn} (h : OkShape B) (rt₁ rt₂ : LArg)
    {as₁ as₂ : List LArg} (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) : LMAnyOk (B rt₁ as₁ k₁) (B rt₂ as₂ k₂) :=
  (h as₁.length).elim
    (fun hfail h1 => False.elim (hfail rt₁ as₁ k₁ rfl _ _ _ h1))
    (fun hcat => CAT1.toAnyOk (hcat rt₁ as₁ rfl) (hcat rt₂ as₂ hlen.symm) hk)
private theorem OkShape.lfail {msg : LArg → List LArg → (LArg → LM LExpr) → String} :
    OkShape (fun rt as k => LeanLCNF.lfail (msg rt as k)) :=
  fun _ => .inl fun _ _ _ _ _ _ _ h => by cases h
private theorem OkShape.ofCat {B : PrimFn} (h : ∀ rt as, CAT1 (B rt as)) : OkShape B :=
  fun _ => .inr fun rt as _ => h rt as
private theorem OptShape.withFallback {F : OptPrimFn} {FB : PrimFn}
    (hF : OptShape F) (hFB : OkShape FB) :
    OkShape (fun rt as k => match F rt as k with | some m => m | none => FB rt as k) := fun len =>
  (hF len).elim
    (fun hnone => (hFB len).elim
      (fun hf => .inl fun rt as k hl n e n' h => by
        dsimp only at h; rw [hnone rt as k hl] at h; exact hf rt as k hl n e n' h)
      (fun hc => .inr fun rt as hl =>
        cat1_of_eq (hc rt as hl) fun k => by dsimp only; rw [hnone rt as k hl]))
    (fun hsome => .inr fun rt as hl => by
      obtain ⟨_, hG, hcat⟩ := hsome rt as hl
      exact cat1_of_eq hcat fun k => by dsimp only; rw [hG k])
private theorem OkShape.ofParse {α : Type} {p : Option α} {F : α → OptPrimFn} {FB : PrimFn}
    (hF : ∀ tag, OptShape (F tag)) (hFB : OkShape FB) :
    OkShape (fun rt as k =>
      match p.bind (F · rt as k) with | some m => m | none => FB rt as k) := by
  cases p with | none => exact hFB | some tag => exact (hF tag).withFallback hFB
private def OptShapeN (n : Nat) (F : OptPrimFn) : Prop :=
  (∀ rt as, as.length = n → ∃ G : (LArg → LM LExpr) → LM LExpr,
    (∀ k, F rt as k = some (G k)) ∧ CAT1 G) ∧
  (∀ rt as k, as.length ≠ n → F rt as k = none)
private theorem OptShapeN.toOptShape {n : Nat} {F : OptPrimFn} (h : OptShapeN n F) :
    OptShape F := fun len =>
  if he : len = n then .inr fun rt as hl => h.1 rt as (hl.trans he)
  else .inl fun rt as k hl => h.2 rt as k fun e => he (hl.symm.trans e)
private theorem optN0 {F : OptPrimFn} {G : LArg → (LArg → LM LExpr) → LM LExpr}
    (hc : ∀ rt, CAT1 (G rt)) (h0 : ∀ rt k, F rt [] k = some (G rt k) := by intros; rfl)
    (hn : ∀ rt a t k, F rt (a :: t) k = none := by intros; rfl) : OptShapeN 0 F :=
  ⟨fun rt as hl => (by cases as with | nil => exact ⟨G rt, h0 rt, hc rt⟩ | cons _ _ => cases hl),
   fun rt as k hne => (by
     cases as with | nil => exact absurd rfl hne | cons a t => exact hn rt a t k)⟩
private theorem optNS {n : Nat} {F : OptPrimFn}
    (hc : ∀ a, OptShapeN n (fun rt as k => F rt (a :: as) k))
    (h0 : ∀ rt k, F rt [] k = none := by intros; rfl) : OptShapeN (n + 1) F :=
  ⟨fun rt as hl => (by
     cases as with | nil => cases hl | cons a t => exact (hc a).1 rt t (Nat.succ.inj hl)),
   fun rt as k hne => (by
     cases as with
     | nil => exact h0 rt k
     | cons a t => exact (hc a).2 rt t k fun e => hne (congrArg (· + 1) e))⟩
private theorem optShape1 {F : OptPrimFn} {G : LArg → LArg → (LArg → LM LExpr) → LM LExpr}
    (hc : ∀ rt a, CAT1 (G rt a)) (h1 : ∀ rt a k, F rt [a] k = some (G rt a k) := by intros; rfl)
    (h0 : ∀ rt k, F rt [] k = none := by intros; rfl)
    (h2 : ∀ rt a b t k, F rt (a :: b :: t) k = none := by intros; rfl) : OptShape F :=
  (optNS (fun a => optN0 (hc · a) (h1 · a) (h2 · a)) h0).toOptShape
private theorem optShape2 {F : OptPrimFn}
    {G : LArg → LArg → LArg → (LArg → LM LExpr) → LM LExpr}
    (hc : ∀ rt a b, CAT1 (G rt a b))
    (h2 : ∀ rt a b k, F rt [a, b] k = some (G rt a b k) := by intros; rfl)
    (h0 : ∀ rt k, F rt [] k = none := by intros; rfl)
    (h1 : ∀ rt a k, F rt [a] k = none := by intros; rfl)
    (h3 : ∀ rt a b c t k, F rt (a :: b :: c :: t) k = none := by intros; rfl) : OptShape F :=
  (optNS (fun a => optNS (fun b => optN0 (hc · a b) (h2 · a b) (h3 · a b)) (h1 · a)) h0).toOptShape
private theorem OkShape.override1 {G : LArg → LArg → (LArg → LM LExpr) → LM LExpr} {FB : PrimFn}
    (hc : ∀ rt a, CAT1 (G rt a)) (hFB : OkShape FB) :
    OkShape (fun rt as k => match as with | [a] => G rt a k | _ => FB rt as k) := fun len =>
  if h1 : len = 1 then
    .inr fun rt as hl => by obtain ⟨a, rfl⟩ := len1_eq (hl.trans h1); exact hc rt a
  else
    have heq : ∀ rt as k, as.length = len →
        (match as with | [a] => G rt a k | _ => FB rt as k) = FB rt as k := fun _ as _ hl => by
      rcases as with _ | ⟨_, _ | _⟩ <;> first | rfl | exact absurd hl.symm h1
    (hFB len).elim
      (fun hf => .inl fun rt as k hl n e n' hr => hf rt as k hl n e n' (heq rt as k hl ▸ hr))
      (fun hc' => .inr fun rt as hl => cat1_of_eq (hc' rt as hl) fun k => heq rt as k hl)
private theorem OkShape.override2 {G : LArg → LArg → LArg → (LArg → LM LExpr) → LM LExpr}
    {FB : PrimFn} (hc : ∀ rt a b, CAT1 (G rt a b)) (hFB : OkShape FB) :
    OkShape (fun rt as k => match as with | [a, b] => G rt a b k | _ => FB rt as k) := fun len =>
  if h2 : len = 2 then
    .inr fun rt as hl => by obtain ⟨a, b, rfl⟩ := len2_eq (hl.trans h2); exact hc rt a b
  else
    have heq : ∀ rt as k, as.length = len →
        (match as with | [a, b] => G rt a b k | _ => FB rt as k) = FB rt as k := fun _ as _ hl => by
      rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | rfl | exact absurd hl.symm h2
    (hFB len).elim
      (fun hf => .inl fun rt as k hl n e n' hr => hf rt as k hl n e n' (heq rt as k hl ▸ hr))
      (fun hc' => .inr fun rt as hl => cat1_of_eq (hc' rt as hl) fun k => heq rt as k hl)

/-! ## Unary `CAT1` Lemmas & `OkShape` for Runtime Primitives -/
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
      have hsl : LMTotal (call1 slowFn [i64, i64, i64, i64] i64 [rt, imm64 code, a, b] fun r =>
            convW 64 resW r fun r' => pure (.jump lbl [.bits resW] [r'])) :=
        call1_total _ _ _ _ fun r => convW_total 64 resW r fun r' =>
          LMTotal.pure (.jump lbl [.bits resW] [r'])
      exact LMTotal.bind_expr (hfast lbl _ hsl) fun ef =>
        LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz both ef es)).1 k m2 e2 m2' h2,
   tagBin_total rt slowFn code resW a b hfast⟩
private theorem uintOfNat_cat (rt : LArg) (w : Nat) (a : LArg) : CAT1 (uintOfNat rt w a) :=
  ⟨fun k m e m' h => by
    unfold uintOfNat at h; obtain ⟨s, m1, e1, m1', h1⟩ := (isScalarObj_cat a).1 _ m e m' h
    exact (withJoin1_cat (.bits w) fun lbl =>
      LMTotal.bind_expr (call1_total _ _ _ _ fun r => convW_total 64 w r fun r' =>
          LMTotal.pure (.jump lbl [.bits w] [r'])) fun es =>
        LMTotal.bind_expr (op1_total i64 _ _ fun x => convW_total 64 w x fun r' =>
            LMTotal.pure (.jump lbl [.bits w] [r'])) fun ef =>
          LMTotal.pure (.jnz s ef es)).1 k m1 e1 m1' h1,
   uintOfNat_total rt w a⟩
private theorem uintToNat_cat (rt : LArg) (w : Nat) (a : LArg) : CAT1 (uintToNat rt w a) := by
  unfold uintToNat; by_cases hw : w < 64
  · simp only [hw, ↓reduceIte]; exact CAT1.bind (convW_cat w 64 a) boxSmall_cat
  · simp only [hw, ↓reduceIte]
    exact CAT1.bind (convW_cat w 64 a) fun x => withJoin1_cat i64 fun lbl =>
      LMTotal.bind_expr (call1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
        LMTotal.bind_expr (boxSmall_total x fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ef =>
          op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok => LMTotal.pure (.jnz ok ef es)
private theorem natDivMod_cat (rt : LArg) (code : Nat) (opCode : OpCode [i64, i64] [i64])
    (a b z : LArg) :
    CAT1 (tagBin rt "lcnf_nat_slow" code 64 a b fun _ j => lshr64 b (imm64 1) fun y =>
      cmpOp .eq 64 y (imm64 0) fun c => do
        let e ← lshr64 a (imm64 1) fun x =>
          LeanLCNF.op1 i64 opCode [x, y] fun q => boxSmall q fun r => pure (j r)
        pure (.jnz c (j z) e)) :=
  tagBin_cat rt "lcnf_nat_slow" code 64 a b fun _ _ _ =>
    op1_total i64 _ _ fun _ => op1_total .bool _ _ fun _ =>
      LMTotal.bind_expr (op1_total i64 _ _ fun _ => op1_total i64 opCode _ fun q =>
        boxSmall_total q fun _ => LMTotal.pure _) fun _ => LMTotal.pure _
private theorem natCmp_cat (rt : LArg) (code : Nat) (o : CmpOp) (a b : LArg) :
    CAT1 (tagBin rt "lcnf_nat_slow" code 8 a b
      fun _ j => cmpOp o 64 a b fun c => boolToU8 c fun r => pure (j r)) :=
  tagBin_cat rt "lcnf_nat_slow" code 8 a b fun _ _ _ =>
    op1_total .bool _ _ fun c => boolToU8_total c fun _ => LMTotal.pure _
private theorem natPred_cat (rt a : LArg) :
    CAT1 (fun k => isScalarObj a fun s => withJoin1 i64 k fun j => do
      let slow ← rtCall1 rt "lcnf_nat_slow" [imm64 17, a, imm64 1] 64 fun r => pure (j r)
      let fast ← cmpOp .eq 64 a (imm64 1) fun z => do
        let e ← sub64 a (imm64 2) fun r => pure (j r); pure (.jnz z (j (imm64 1)) e)
      pure (.jnz s fast slow)) :=
  CAT1.bind (isScalarObj_cat a) fun s => withJoin1_cat i64 fun lbl =>
    LMTotal.bind_expr (rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
    LMTotal.bind_expr (op1_total .bool _ _ fun z => LMTotal.bind_expr
      (op1_total i64 _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun esub =>
      LMTotal.pure (.jnz z (.jump lbl [i64] [imm64 1]) esub)) fun ef =>
    LMTotal.pure (.jnz s ef es)
private theorem natPrimOp?_shape (tag : NatPrimOp) : OptShape (fun rt => natPrimOp? rt tag) := by
  cases tag with
  | add =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ hsl =>
      op1_total i64 (.sub i64) _ fun _ => op1_total i64 (.add i64) _ fun _ =>
      op1_total .bool (.cmp .ult i64) _ fun _ => LMTotal.bind_expr hsl fun _ => LMTotal.pure _
  | sub =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ _ =>
      op1_total .bool (.cmp .ult i64) _ fun _ => LMTotal.bind_expr
        (op1_total i64 (.sub i64) _ fun _ => op1_total i64 (.add i64) _ fun _ => LMTotal.pure _)
        fun _ => LMTotal.pure _
  | mul =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ hsl =>
      op1_total i64 (.lshr i64) _ fun _ => op1_total i64 (.lshr i64) _ fun _ =>
      op2_total i64 i64 (.umulw 64) _ fun lo _ => op1_total i64 (.lshr i64) _ fun _ =>
      op1_total i64 (.or i64) _ fun _ => op1_total .bool (.cmp .ne i64) _ fun _ =>
      LMTotal.bind_expr (boxSmall_total lo fun _ => LMTotal.pure _) fun _ =>
      LMTotal.bind_expr hsl fun _ => LMTotal.pure _
  | div => exact optShape2 fun rt a b => natDivMod_cat rt _ (.udiv 64) a b (imm64 1)
  | mod => exact optShape2 fun rt a b => natDivMod_cat rt _ (.urem 64) a b a
  | decEq => exact optShape2 fun rt a b => natCmp_cat rt _ .eq a b
  | decLt => exact optShape2 fun rt a b => natCmp_cat rt _ .ult a b
  | decLe => exact optShape2 fun rt a b => natCmp_cat rt _ .ule a b
  | shiftRight =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ _ =>
      op1_total i64 (.lshr i64) _ fun _ => op1_total .bool (.cmp .ult i64) _ fun _ =>
      LMTotal.bind_expr (op1_total i64 (.add i64) _ fun _ => op1_total i64 (.lshr i64) _ fun x =>
        boxSmall_total x fun _ => LMTotal.pure _) fun _ => LMTotal.pure _
  | shiftLeft =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ hsl =>
      op1_total i64 (.lshr i64) _ fun _ => op1_total .bool (.cmp .ult i64) _ fun _ =>
      LMTotal.bind_expr
        (op1_total i64 (.lshr i64) _ fun _ => op1_total i64 (.shl i64) _ fun z =>
         op1_total i64 (.lshr i64) _ fun _ => op1_total .bool (.cmp .eq i64) _ fun _ =>
         op1_total i64 (.lshr i64) _ fun _ => op1_total .bool (.cmp .eq i64) _ fun _ =>
         LMTotal.bind_expr (boxSmall_total z fun _ => LMTotal.pure _) fun _ =>
         LMTotal.bind_expr hsl fun _ => LMTotal.bind_expr hsl fun _ => LMTotal.pure _)
        fun _ => LMTotal.bind_expr hsl fun _ => LMTotal.pure _
  | land =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ _ =>
      op1_total i64 (.and i64) _ fun _ => LMTotal.pure _
  | lor =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ _ =>
      op1_total i64 (.or i64) _ fun _ => LMTotal.pure _
  | xor =>
    exact optShape2 fun rt a b => tagBin_cat rt "lcnf_nat_slow" _ 64 a b fun _ _ _ =>
      op1_total i64 (.xor i64) _ fun _ => op1_total i64 (.or i64) _ fun _ => LMTotal.pure _
  | pow | gcd => exact optShape2 fun rt _ _ => rtCall1_cat rt "lcnf_nat_slow" _ 64
  | pred => exact optShape1 fun rt a => natPred_cat rt a
  | log2 => exact optShape1 fun rt a => rtCall1_cat rt "lcnf_nat_slow" [imm64 19, a, imm64 1] 64
  | reprFast => exact optShape1 fun rt a => rtCall1_cat rt "lcnf_nat_to_str" [a] 64
private theorem natPrim_shape (op : String) : OkShape (natPrim · op) :=
  OkShape.ofParse natPrimOp?_shape OkShape.lfail
public theorem natPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (natPrim rt₁ op as₁ k₁) (natPrim rt₂ op as₂ k₂) :=
  (natPrim_shape op).toAnyOk rt₁ rt₂ hlen hk
private theorem uintDivMod_cat (w : Nat) (code : OpCode [.bits w, .bits w] [.bits w])
    (a b zVal : LArg) :
    CAT1 (fun k => withJoin1 (.bits w) k fun j => do
      let e ← LeanLCNF.op1 (.bits w) code [a, b] fun q => pure (j q)
      cmpOp .eq w b (imm w 0) fun z => pure (.jnz z (j zVal) e)) :=
  withJoin1_cat (.bits w) fun lbl =>
    LMTotal.bind_expr (op1_total (.bits w) code [a, b] fun q =>
        LMTotal.pure (.jump lbl [.bits w] [q])) fun ee =>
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
private theorem uintOfNatLT_shape (w : Nat) : OptShape (fun rt => uintPrimOp? rt w .ofNatLT) :=
  fun len =>
    if h1 : len = 1 then .inr fun rt as hl => by
      obtain ⟨a, rfl⟩ := len1_eq (hl.trans h1)
      exact ⟨uintOfNat rt w a, fun _ => rfl, uintOfNat_cat rt w a⟩
    else if h2 : len = 2 then .inr fun rt as hl => by
      obtain ⟨a, _, rfl⟩ := len2_eq (hl.trans h2)
      exact ⟨uintOfNat rt w a, fun _ => rfl, uintOfNat_cat rt w a⟩
    else .inl fun _ as _ hl => by
      rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        first | rfl | exact absurd hl.symm h1 | exact absurd hl.symm h2
private theorem uintPrimOp?_shape (w : Nat) (tag : UintPrimOp) :
    OptShape (fun rt => uintPrimOp? rt w tag) := by
  cases tag with
  | ofNatLT => exact uintOfNatLT_shape w
  | add | sub | mul | land | lor | xor => exact optShape2 fun _ a b => op1_cat (.bits w) _ [a, b]
  | shiftLeft | shiftRight => exact optShape2 fun _ a b => uintShift_cat w _ a b
  | div | mod => exact optShape2 fun _ a b => uintDivMod_cat w _ a b _
  | decEq | decLt | decLe => exact optShape2 fun _ a b => uintCmp_cat _ w a b
  | complement | neg => exact optShape1 fun _ a => op1_cat (.bits w) _ [a]
  | fromNat => exact optShape1 fun rt a => uintOfNat_cat rt w a
  | ofBitVec => exact optShape1 fun rt a =>
      CAT1.bind0 (uintOfNat_cat rt w a) fun _ => emitDec1_cat rt a .tobject true
  | toNat => exact optShape1 fun rt a => uintToNat_cat rt w a
  | repr => exact optShape1 fun rt a =>
      CAT1.bind (uintToNat_cat rt w a) fun n => rtCall1_cat rt "lcnf_nat_to_str" [n] 64
  | toUInt8 | toUInt16 | toUInt32 | toUInt64 => exact optShape1 fun _ a => convW_cat w _ a
  | toFloat => exact optShape1 fun rt a =>
      CAT1.bind (convW_cat w 64 a) fun x => rtCall1_cat rt "lcnf_float_un" [imm64 15, x] 64
private theorem uintPrim_shape (w : Nat) (op : String) : OkShape (uintPrim · w op) :=
  OkShape.ofParse (uintPrimOp?_shape w) OkShape.lfail
public theorem uintPrim_anyOk (rt₁ rt₂ : LArg) (w : Nat) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (uintPrim rt₁ w op as₁ k₁) (uintPrim rt₂ w op as₂ k₂) :=
  (uintPrim_shape w op).toAnyOk rt₁ rt₂ hlen hk
private theorem arrayPrimOp?_shape (tag : ArrayPrimOp) :
    OptShape (fun rt => arrayPrimOp? rt tag) := by
  cases tag with
  | empty => exact optShape1 fun rt _ => rtCall1_cat rt _ _ 64
  | mkEmpty | mk | toList | pop => exact optShape2 fun rt _ _ => rtCall1_cat rt _ _ 64
  | push | replicate =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
  | size => exact optShape2 fun _ _ arr => CAT1.bind (loadAt_cat i64 arr 8) boxSmall_cat
  | usize => exact optShape2 fun _ _ arr => loadAt_cat i64 arr 8
  | getBang | getBangBorrowed | get | getBorrowed | uget | ugetBorrowed | setBang
  | swapIfInBounds =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
  | set | uset =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
  | swap =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ => optNS fun _ => optNS fun _ =>
      optNS fun _ => optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
  | propagateMark =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ => optNS fun ys =>
      optN0 fun _ => CAT1.pure ys).toOptShape
private theorem arrayPrim_shape (op : String) : OkShape (arrayPrim · op) :=
  OkShape.ofParse arrayPrimOp?_shape OkShape.lfail
public theorem arrayPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (arrayPrim rt₁ op as₁ k₁) (arrayPrim rt₂ op as₂ k₂) :=
  (arrayPrim_shape op).toAnyOk rt₁ rt₂ hlen hk
private theorem runExtPrim_shape (parts : List String) : OkShape (runExtPrim · parts) :=
  fun len => by
  cases h : extPrimSpec? parts len with
  | none =>
    exact .inl fun rt as k hl _ _ _ hr => by
      dsimp only at hr; unfold runExtPrim at hr; rw [hl, h] at hr; cases hr
  | some act =>
    refine .inr fun rt as hl => ?_
    cases act with
    | rtCall fn specs rw =>
      exact cat1_of_eq (rtCall1_cat rt fn (specs.map (evalExtArgSpec as)) rw)
        fun _ => by dsimp only; unfold runExtPrim; rw [hl, h]
    | constImm w v =>
      exact cat1_of_eq (CAT1.pure (imm w v))
        fun _ => by dsimp only; unfold runExtPrim; rw [hl, h]
    | rtSpill0Call sidx fn specs rw =>
      let args := specs.map (evalExtArgSpec as); let sarg := as.getD sidx (imm64 0)
      exact cat1_of_eq (CAT1.bind (convW_cat (argBitsWidth sarg) 64 sarg) fun s64 =>
          ⟨fun k n e n' hr => by
            obtain ⟨m, eg, m', hg⟩ := (storeAt_cat i64 s64 rt 0).1 _ n e n' hr
            exact (rtCall1_cat rt fn args rw).1 k m eg m' hg,
           fun hk => (storeAt_cat i64 s64 rt 0).2 ((rtCall1_cat rt fn args rw).2 hk)⟩)
        fun _ => by dsimp only; unfold runExtPrim; rw [hl, h]
private theorem stringPrimOp?_shape (tag : StringPrimOp) :
    OptShape (fun rt => stringPrimOp? rt tag) := by
  cases tag with
  | length => exact optShape1 fun _ s => CAT1.bind (loadAt_cat i64 s 24) boxSmall_cat
  | utf8ByteSize =>
    exact optShape1 fun _ s => CAT1.bind (loadAt_cat i64 s 8) fun n =>
      CAT1.bind (op1_cat i64 (.sub i64) [n, imm64 1]) boxSmall_cat
  | toList | ofList => exact optShape1 fun rt _ => rtCall1_cat rt _ _ 64
  | propagateMark => exact optShape2 fun _ _ i => CAT1.pure i
  | push | append | decEq | decidableLT | compare | posGet2 | posNext2 | posAtEnd | posIsValid =>
    exact optShape2 fun rt _ _ => rtCall1_cat rt _ _ _
  | posGet3 | posNext3 | posExtract | posUtf8Byte =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ _).toOptShape
private theorem stringPrim_shape (parts : List String) : OkShape (stringPrim · parts) :=
  OkShape.ofParse stringPrimOp?_shape (runExtPrim_shape ("String" :: parts))
public theorem stringPrim_anyOk (rt₁ rt₂ : LArg) (parts : List String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (stringPrim rt₁ parts as₁ k₁) (stringPrim rt₂ parts as₂ k₂) :=
  (stringPrim_shape parts).toAnyOk rt₁ rt₂ hlen hk
private theorem byteArrayPrimOp?_shape (tag : ByteArrayPrimOp) :
    OptShape (fun rt => byteArrayPrimOp? rt tag) := by
  cases tag with
  | empty => exact (optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
  | emptyWithCapacity | mk | data => exact optShape1 fun rt _ => rtCall1_cat rt _ _ 64
  | size => exact optShape1 fun _ ba => CAT1.bind (loadAt_cat i64 ba 8) boxSmall_cat
  | usize => exact optShape1 fun _ ba => loadAt_cat i64 ba 8
  | propagateMark => exact optShape2 fun _ _ b => CAT1.pure b
  | push | getBang | decEq | decidableLT | compare =>
    exact optShape2 fun rt _ _ => rtCall1_cat rt _ _ _
  | get | uget | setBang =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ _).toOptShape
  | set | uset =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
private theorem byteArrayPrim_shape (op : String) : OkShape (byteArrayPrim · op) :=
  OkShape.ofParse byteArrayPrimOp?_shape fun len =>
    if hc : (((op == "hash" || op == "validateUTF8") && len == 1) ||
        (op == "copySlice" && len == 6)) = true then
      (runExtPrim_shape ["ByteArray", op] len).elim
        (fun hf => .inl fun rt as k hl n e n' hr => by
          rw [hl, ite_eq_left hc] at hr; exact hf rt as k hl n e n' hr)
        (fun hcat => .inr fun rt as hl =>
          cat1_of_eq (hcat rt as hl) fun _ => by rw [hl, ite_eq_left hc])
    else .inl fun rt as k hl _ _ _ hr => by rw [hl, ite_eq_right hc] at hr; cases hr
public theorem byteArrayPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (byteArrayPrim rt₁ op as₁ k₁) (byteArrayPrim rt₂ op as₂ k₂) :=
  (byteArrayPrim_shape op).toAnyOk rt₁ rt₂ hlen hk
private theorem ok1 {B : PrimFn} {G : LArg → LArg → (LArg → LM LExpr) → LM LExpr}
    (hc : ∀ rt a, CAT1 (G rt a)) (h1 : ∀ rt a k, B rt [a] k = G rt a k := by intros; rfl)
    (h0 : ∀ rt k, ∃ m, B rt [] k = lfail m := by intros; exact ⟨_, rfl⟩)
    (h2 : ∀ rt a b k, ∃ m, B rt [a, b] k = lfail m := by intros; exact ⟨_, rfl⟩)
    (h3 : ∀ rt a b c t k, ∃ m, B rt (a :: b :: c :: t) k = lfail m := by intros; exact ⟨_, rfl⟩) :
    OkShape B := fun len =>
  if hl1 : len = 1 then .inr fun rt as hl => by
    obtain ⟨a, rfl⟩ := len1_eq (hl.trans hl1); exact cat1_of_eq (hc rt a) (h1 rt a)
  else .inl fun rt as k hl _ _ _ hr => by
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · obtain ⟨_, e⟩ := h0 rt k; rw [e] at hr; cases hr
    · exact absurd hl.symm hl1
    · obtain ⟨_, e⟩ := h2 rt a b k; rw [e] at hr; cases hr
    · obtain ⟨_, e⟩ := h3 rt a b c t k; rw [e] at hr; cases hr
private theorem ok2 {B : PrimFn} {G : LArg → LArg → LArg → (LArg → LM LExpr) → LM LExpr}
    (hc : ∀ rt a b, CAT1 (G rt a b)) (h2 : ∀ rt a b k, B rt [a, b] k = G rt a b k := by intros; rfl)
    (h0 : ∀ rt k, ∃ m, B rt [] k = lfail m := by intros; exact ⟨_, rfl⟩)
    (h1 : ∀ rt a k, ∃ m, B rt [a] k = lfail m := by intros; exact ⟨_, rfl⟩)
    (h3 : ∀ rt a b c t k, ∃ m, B rt (a :: b :: c :: t) k = lfail m := by intros; exact ⟨_, rfl⟩) :
    OkShape B := fun len =>
  if hl2 : len = 2 then .inr fun rt as hl => by
    obtain ⟨a, b, rfl⟩ := len2_eq (hl.trans hl2); exact cat1_of_eq (hc rt a b) (h2 rt a b)
  else .inl fun rt as k hl _ _ _ hr => by
    rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    · obtain ⟨_, e⟩ := h0 rt k; rw [e] at hr; cases hr
    · obtain ⟨_, e⟩ := h1 rt a k; rw [e] at hr; cases hr
    · exact absurd hl.symm hl2
    · obtain ⟨_, e⟩ := h3 rt a b c t k; rw [e] at hr; cases hr
private def floatPrimAux (op : String) (p : Option FloatPrimOp) (rt : LArg) (as : List LArg)
    (k : LArg → LM LExpr) : LM LExpr :=
  match p, as with
  | some .idCast, [a] => k a
  | some .ofScientific, [m, s, e] => rtCall1 rt "lcnf_float_of_sci" [m, s, e] 64 k
  | some tag, [a, b] => match tag.binCode? with
    | some (c, rw) => rtCall1 rt "lcnf_float_bin" [imm64 c, a, b] rw k
    | none => lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/2"
  | some tag, [a] => match tag.unCode? with
    | some (c, rw) => rtCall1 rt "lcnf_float_un" [imm64 c, a] rw k
    | none => lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/1"
  | _, _ => lfail s!"LeanLCNF: unsupported Float primitive Float.{op}/{as.length}"
private theorem floatPrimAux_shape (op : String) (p : Option FloatPrimOp) :
    OkShape (floatPrimAux op p) := by
  cases p with
  | none => exact fun _ => .inl fun _ _ _ _ _ _ _ hr => by cases hr
  | some tag =>
    cases tag with
    | idCast => exact ok1 fun _ a => CAT1.pure a
    | ofScientific =>
      intro len
      if hl3 : len = 3 then
        exact .inr fun rt as hl => by
          obtain ⟨m, s, e, rfl⟩ := len3_eq (hl.trans hl3)
          exact rtCall1_cat rt "lcnf_float_of_sci" [m, s, e] 64
      else
        exact .inl fun _ as _ hl _ _ _ hr => by
          rcases as with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;>
            first | cases hr | exact absurd hl.symm hl3
    | add | sub | mul | div | beq | decLt | decLe | binExt _ =>
      exact ok2 fun rt _ _ => rtCall1_cat rt "lcnf_float_bin" _ _
    | neg | abs | sqrt | isNaN | isInf | isFinite | toUInt64 | toUInt32 | toUInt16 | toUInt8
    | toInt64 | unExt _ => exact ok1 fun rt _ => rtCall1_cat rt "lcnf_float_un" _ _
private theorem floatPrim_shape (op : String) : OkShape (floatPrim · op) :=
  floatPrimAux_shape op (parseFloatOp? op)
public theorem floatPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (floatPrim rt₁ op as₁ k₁) (floatPrim rt₂ op as₂ k₂) :=
  (floatPrim_shape op).toAnyOk rt₁ rt₂ hlen hk
private def charPrimAux (op : String) (p : Option CharPrimOp) (rt : LArg) (as : List LArg)
    (k : LArg → LM LExpr) : LM LExpr :=
  match p, as with
  | some .fromNat, [n] => rtCall1 rt "lcnf_char_op" [imm64 0, n] 32 k
  | some .ofNatAux, [n, _] => uintOfNat rt 64 n fun r => convW 64 32 r k
  | some .utf8Size, [c] => rtCall1 rt "lcnf_char_op" [imm64 1, c] 64 k
  | _, _ => lfail s!"LeanLCNF: unsupported Char primitive Char.{op}/{as.length}"
private theorem charPrimAux_shape (op : String) (p : Option CharPrimOp) :
    OkShape (charPrimAux op p) := by
  cases p with
  | none => exact fun _ => .inl fun _ _ _ _ _ _ _ hr => by cases hr
  | some tag =>
    cases tag with
    | fromNat | utf8Size => exact ok1 fun rt _ => rtCall1_cat rt _ _ _
    | ofNatAux => exact ok2 fun rt n _ => CAT1.bind (uintOfNat_cat rt 64 n) (convW_cat 64 32)
private theorem charPrim_shape (op : String) : OkShape (charPrim · op) :=
  charPrimAux_shape op (parseCharOp? op)
public theorem charPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (charPrim rt₁ op as₁ k₁) (charPrim rt₂ op as₂ k₂) :=
  (charPrim_shape op).toAnyOk rt₁ rt₂ hlen hk
private theorem intNatLike_cat (rt : LArg) (code : Nat) (a : LArg) :
    CAT1 (fun k => isScalarObj a fun s => withJoin1 i64 k fun j => do
      let slow : LM LExpr :=
        rtCall1 rt "lcnf_int_op" [imm64 code, a, imm64 1] 64 fun r => pure (j r)
      let fast ← lshr64 a (imm64 63) fun top => cmpOp .eq 64 top (imm64 0) fun ok => do
        pure (.jnz ok (j a) (← slow))
      pure (.jnz s fast (← slow))) :=
  CAT1.bind (isScalarObj_cat a) fun s => withJoin1_cat i64 fun lbl =>
    have hsl : LMTotal (rtCall1 rt "lcnf_int_op" [imm64 code, a, imm64 1] 64
          fun r => pure (.jump lbl [i64] [r])) :=
      rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])
    LMTotal.bind_expr (op1_total i64 _ _ fun _ => op1_total .bool _ _ fun ok =>
        LMTotal.bind_expr hsl fun es2 => LMTotal.pure (.jnz ok (.jump lbl [i64] [a]) es2)) fun ef =>
      LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz s ef es)
private theorem intAddSub_cat (rt : LArg) (code : Nat) (opCode : OpCode [i64, i64] [i64])
    (a b : LArg) :
    CAT1 (tagBin rt "lcnf_int_op" code 64 a b (fun slow j =>
      LeanLCNF.op1 i64 (.ashr i64) [a, imm64 1] fun x =>
      LeanLCNF.op1 i64 (.ashr i64) [b, imm64 1] fun y =>
      LeanLCNF.op1 i64 opCode [x, y] fun s => intFitsSmall s fun ok => do
        let e ← boxSmall s fun r => pure (j r)
        pure (.jnz ok e (← slow)))) :=
  tagBin_cat rt "lcnf_int_op" code 64 a b fun lbl _ hsl =>
    op1_total i64 _ _ fun _ => op1_total i64 _ _ fun _ => op1_total i64 opCode _ fun s =>
      intFitsSmall_total s fun ok =>
        LMTotal.bind_expr (boxSmall_total s fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
          LMTotal.bind_expr hsl fun es => LMTotal.pure (.jnz ok ee es)
private theorem intCmp_cat (rt : LArg) (code : Nat) (o : CmpOp) (a b : LArg) :
    CAT1 (tagBin rt "lcnf_int_op" code 8 a b
      (fun _ j => cmpOp o 64 a b fun c => boolToU8 c fun r => pure (j r))) :=
  tagBin_cat rt "lcnf_int_op" code 8 a b fun lbl _ _ =>
    op1_total .bool _ _ fun c => boolToU8_total c fun r => LMTotal.pure (.jump lbl [i8] [r])
private theorem intPrimOp?_shape (tag : IntPrimOp) : OptShape (fun rt => intPrimOp? rt tag) := by
  cases tag with
  | fromNat | natAbs => exact optShape1 fun rt a => intNatLike_cat rt _ a
  | add | sub => exact optShape2 fun rt a b => intAddSub_cat rt _ _ a b
  | decEq | decLt | decLe => exact optShape2 fun rt a b => intCmp_cat rt _ _ a b
  | negSucc | neg | decNonneg => exact optShape1 fun rt _ => rtCall1_cat rt _ _ _
  | mul | ediv | emod | tdiv | tmod => exact optShape2 fun rt _ _ => rtCall1_cat rt _ _ 64
  | divExact =>
    exact (optNS fun _ => optNS fun _ => optNS fun _ =>
      optN0 fun rt => rtCall1_cat rt _ _ 64).toOptShape
private theorem intPrim_shape (op : String) : OkShape (intPrim · op) :=
  OkShape.ofParse intPrimOp?_shape OkShape.lfail
public theorem intPrim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (intPrim rt₁ op as₁ k₁) (intPrim rt₂ op as₂ k₂) :=
  (intPrim_shape op).toAnyOk rt₁ rt₂ hlen hk
private theorem int64ToInt_cat (rt a : LArg) :
    CAT1 (fun k => convW (argBitsWidth a) 64 a fun x => withJoin1 i64 k fun j => do
      let slow ← rtCall1 rt "lcnf_int_op" [imm64 13, x, imm64 1] 64 fun r => pure (j r)
      let fast ← boxSmall x fun r => pure (j r)
      intFitsSmall x fun ok => pure (.jnz ok fast slow)) :=
  CAT1.bind (convW_cat (argBitsWidth a) 64 a) fun x => withJoin1_cat i64 fun lbl =>
    LMTotal.bind_expr (rtCall1_total _ _ _ _ fun r => LMTotal.pure (.jump lbl [i64] [r])) fun es =>
      LMTotal.bind_expr (boxSmall_total x fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ef =>
        intFitsSmall_total x fun ok => LMTotal.pure (.jnz ok ef es)
private theorem int64Prim_shape (op : String) : OkShape (int64Prim · op) := by
  have hfb := runExtPrim_shape ["Int64", op]; unfold int64Prim
  cases parseInt64Op? op with
  | none => exact hfb
  | some tag =>
    cases tag with
    | fromNat => exact OkShape.override1 (fun rt n => uintOfNat_cat rt 64 n) hfb
    | toInt => exact OkShape.override1 int64ToInt_cat hfb
    | decEq => exact OkShape.override2 (fun _ a b => uintCmp_cat .eq 64 a b) hfb
    | decLt => exact OkShape.override2 (fun _ a b => uintCmp_cat .slt 64 a b) hfb
    | decLe => exact OkShape.override2 (fun _ a b => uintCmp_cat .sle 64 a b) hfb
    | add | sub | mul | land | lor | xor | neg | complement =>
      exact (uintPrimOp?_shape 64 _).withFallback OkShape.lfail
public theorem int64Prim_anyOk (rt₁ rt₂ : LArg) (op : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (int64Prim rt₁ op as₁ k₁) (int64Prim rt₂ op as₂ k₂) :=
  (int64Prim_shape op).toAnyOk rt₁ rt₂ hlen hk
private theorem objTagNat_cat (x : LArg) : CAT1 (objTagNat x) := by
  change CAT1 (fun k => objTagNat x k); dsimp only [objTagNat]
  exact CAT1.bind (isScalarObj_cat x) fun s => withJoin1_cat i64 fun lbl =>
    LMTotal.bind_expr (loadAt_total i8 x 7 fun t => convW_total 8 64 t fun t64 =>
      boxSmall_total t64 fun r => LMTotal.pure (.jump lbl [i64] [r])) fun ee =>
      LMTotal.pure (.jnz s (.jump lbl [i64] [x]) ee)
private theorem getObjTagNat_shape :
    OkShape (fun _ as k => match as with
      | [_, x] | [x] => objTagNat x k
      | _ => lfail s!"LeanLCNF: unsupported getObjTagNat arity {as.length}") := fun len =>
  if h1 : len = 1 then
    .inr fun _ as hl => by obtain ⟨x, rfl⟩ := len1_eq (hl.trans h1); exact objTagNat_cat x
  else if h2 : len = 2 then
    .inr fun _ as hl => by obtain ⟨_, x, rfl⟩ := len2_eq (hl.trans h2); exact objTagNat_cat x
  else .inl fun _ as _ hl _ _ _ hr => by
    rcases as with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
      first | cases hr | exact absurd hl.symm h1 | exact absurd hl.symm h2
private theorem outOfBounds_shape :
    OkShape (fun rt as k => match as with
      | [dv] => rtCall1 rt "lcnf_oob" [dv] 64 k
      | _ => lfail s!"LeanLCNF: unsupported outOfBounds arity {as.length}") := fun len =>
  if h1 : len = 1 then .inr fun rt as hl => by
    obtain ⟨a, rfl⟩ := len1_eq (hl.trans h1); exact rtCall1_cat rt "lcnf_oob" [a] 64
  else .inl fun _ as _ hl _ _ _ hr => by
    rcases as with _ | ⟨_, _ | _⟩ <;> first | cases hr | exact absurd hl.symm h1
private theorem externPrim_shape (name : String) : OkShape (externPrim · name) := by
  unfold externPrim; dsimp only
  cases classifyPrimParts (splitDot name) with
  | none => exact runExtPrim_shape (splitDot name)
  | some fam =>
    cases fam with
    | nat op => exact natPrim_shape op
    | array op => exact arrayPrim_shape op
    | string rest => exact stringPrim_shape rest
    | byteArray op => exact byteArrayPrim_shape op
    | float op => exact floatPrim_shape op
    | char op => exact charPrim_shape op
    | int op => exact intPrim_shape op
    | int64 op => exact int64Prim_shape op
    | uint w op => exact uintPrim_shape w op
    | getObjTagNat => exact getObjTagNat_shape
    | getNumBits => exact OkShape.ofCat fun _ _ => CAT1.pure (imm64 (2 * 64 + 1))
    | outOfBounds => exact outOfBounds_shape
public theorem externPrim_anyOk (rt₁ rt₂ : LArg) (name : String) {as₁ as₂ : List LArg}
    (hlen : as₁.length = as₂.length) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (externPrim rt₁ name as₁ k₁) (externPrim rt₂ name as₂ k₂) :=
  (externPrim_shape name).toAnyOk rt₁ rt₂ hlen hk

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
    cases hzx : z == x with
    | false => rw [hzx] at hz; exact h.2.2.2.2.1 z a₁ t hz
    | true => rw [hzx] at hz; injection hz with hp; cases (Prod.mk.inj hp).2; exact ⟨r₂, rfl⟩,
   h.2.2.2.2.2⟩
public theorem LCtxSameTypes.bindAll (ps : List LcParam) {as₁ as₂ : List LArg} {c₁ c₂ : LCtx}
    (h1 : as₁.length = ps.length) (h2 : as₂.length = ps.length)
    (h : LCtxSameTypes c₁ c₂) : LCtxSameTypes (c₁.bindAll ps as₁) (c₂.bindAll ps as₂) := by
  induction ps generalizing as₁ as₂ c₁ c₂ with
  | nil =>
    cases as₁ with | cons _ _ => cases h1 | nil =>
    cases as₂ with | cons _ _ => cases h2 | nil => exact h
  | cons p ps ih =>
    cases as₁ with | nil => cases h1 | cons a₁ as₁ =>
    cases as₂ with | nil => cases h2 | cons a₂ as₂ =>
    exact ih (Nat.succ.inj h1) (Nat.succ.inj h2) (h.bind p.id p.ty a₁ a₂)
private theorem lmBind_anyOk {α : Type} {m₁ m₂ : LM α} {f₁ f₂ : α → LM LExpr} {P : α → α → Prop}
    (hm : ∀ {n₁ a₁ s₁}, m₁.run n₁ = .ok (a₁, s₁) →
      ∀ n₂, ∃ a₂, m₂.run n₂ = .ok (a₂, n₂) ∧ P a₁ a₂)
    (hf : ∀ {a₁ a₂}, P a₁ a₂ → LMAnyOk (f₁ a₁) (f₂ a₂)) :
    LMAnyOk (m₁ >>= f₁) (m₂ >>= f₂) := fun h n₂ => by
  obtain ⟨a₁, _, ha₁, h1⟩ := lmBind_mp h; obtain ⟨a₂, ha₂, hp⟩ := hm ha₁ n₂
  obtain ⟨e₂, n₂', h2⟩ := hf hp h1 n₂; exact ⟨e₂, n₂', lmBind_mpr ⟨a₂, n₂, ha₂, h2⟩⟩
private theorem lmBind2_pure_anyOk {a₁ a₂ b₁ b₂ : LM LExpr} {F₁ F₂ : LExpr → LExpr → LExpr}
    (ha : LMAnyOk a₁ a₂) (hb : LMAnyOk b₁ b₂) :
    LMAnyOk (do let x ← a₁; let y ← b₁; pure (F₁ x y))
            (do let x ← a₂; let y ← b₂; pure (F₂ x y)) := fun h n₂ => by
  obtain ⟨x₁, _, hx₁, h1⟩ := lmBind_mp h; obtain ⟨y₁, _, hy₁, _⟩ := lmBind_mp h1
  obtain ⟨x₂, u₂, hx₂⟩ := ha hx₁ n₂; obtain ⟨y₂, v₂, hy₂⟩ := hb hy₁ u₂
  exact ⟨F₂ x₂ y₂, v₂, lmBind_mpr ⟨x₂, u₂, hx₂, lmBind_mpr ⟨y₂, v₂, hy₂, rfl⟩⟩⟩
private theorem cvar_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {n₁ : Nat} {p₁ : LArg × LcTy} {s₁ : Nat} (h : (c₁.var x).run n₁ = .ok (p₁, s₁)) :
    ∀ n₂, ∃ a₂, (c₂.var x).run n₂ = .ok ((a₂, p₁.2), n₂) := by
  dsimp only [LCtx.var] at h
  cases hlu₁ : c₁.vars.lookup x with
  | none => rw [hlu₁] at h; cases h
  | some p =>
    rw [hlu₁] at h; injection h with hp; have hp1 := (Prod.mk.inj hp).1; subst hp1
    obtain ⟨a₂, hlu₂⟩ := hc.2.2.2.2.1 x p.1 p.2 hlu₁
    exact fun n₂ => ⟨a₂, by dsimp only [LCtx.var]; rw [hlu₂]; rfl⟩
private theorem cvar_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {f₁ f₂ : LArg × LcTy → LM LExpr} (hf : ∀ a₁ a₂ t, LMAnyOk (f₁ (a₁, t)) (f₂ (a₂, t))) :
    LMAnyOk (c₁.var x >>= f₁) (c₂.var x >>= f₂) :=
  lmBind_anyOk (P := fun p₁ p₂ => p₁.2 = p₂.2)
    (fun h n₂ => by obtain ⟨a₂, h2⟩ := cvar_ok_pair hc x h n₂; exact ⟨(a₂, _), h2, rfl⟩)
    (fun {p₁ p₂} h => by cases p₁; cases p₂; cases h; exact hf _ _ _)
private theorem argAt_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg) (t : LcTy)
    {n₁ : Nat} {r₁ : LArg} {s₁ : Nat} (h : (argAt c₁ a t).run n₁ = .ok (r₁, s₁)) :
    ∀ n₂, ∃ r₂, (argAt c₂ a t).run n₂ = .ok (r₂, n₂) := by
  cases a with
  | erased => exact fun n₂ => ⟨_, rfl⟩
  | var x =>
    dsimp only [argAt] at h; obtain ⟨⟨v₁, vt⟩, _, hv₁, h1⟩ := lmBind_mp h
    cases hw : vt.width == t.width with
    | false => rw [ite_eq_right (hw ▸ Bool.false_ne_true)] at h1; cases h1
    | true =>
      intro n₂; obtain ⟨v₂, hv₂⟩ := cvar_ok_pair hc x hv₁ n₂
      exact ⟨v₂, by
        dsimp only [argAt]
        exact lmBind_mpr ⟨(v₂, vt), n₂, hv₂, by rw [ite_eq_left hw]; rfl⟩⟩
private theorem argOwn_ok_pair {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg)
    {n₁ : Nat} {r₁ : LArg} {s₁ : Nat} (h : (argOwn c₁ a).run n₁ = .ok (r₁, s₁)) :
    ∀ n₂, ∃ r₂, (argOwn c₂ a).run n₂ = .ok (r₂, n₂) := by
  cases a with
  | erased => exact fun n₂ => ⟨_, rfl⟩
  | var x =>
    dsimp only [argOwn] at h; obtain ⟨⟨v₁, vt⟩, _, hv₁, _⟩ := lmBind_mp h
    intro n₂; obtain ⟨v₂, hv₂⟩ := cvar_ok_pair hc x hv₁ n₂
    exact ⟨v₂, by dsimp only [argOwn]; exact lmBind_mpr ⟨(v₂, vt), n₂, hv₂, rfl⟩⟩
private theorem mapM_ok_pair {α β : Type} {f₁ f₂ : α → LM β}
    (hf : ∀ a {n₁ r₁ s₁}, (f₁ a).run n₁ = .ok (r₁, s₁) →
      ∀ n₂, ∃ r₂, (f₂ a).run n₂ = .ok (r₂, n₂))
    (xs : List α) {n₁ : Nat} {rs₁ : List β} {s₁ : Nat}
    (h : (xs.mapM f₁).run n₁ = .ok (rs₁, s₁)) :
    ∀ n₂, ∃ rs₂, (xs.mapM f₂).run n₂ = .ok (rs₂, n₂) ∧ rs₁.length = rs₂.length := by
  induction xs generalizing n₁ rs₁ s₁ with
  | nil =>
    rw [List.mapM_nil] at h; injection h with hp; cases (Prod.mk.inj hp).1
    exact fun _ => ⟨[], rfl, rfl⟩
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨r₁, _, hr₁, h1⟩ := lmBind_mp h; obtain ⟨tl₁, _, htl₁, hp⟩ := lmBind_mp h1
    injection hp with hp'; cases (Prod.mk.inj hp').1
    intro n₂; obtain ⟨r₂, hr₂⟩ := hf a hr₁ n₂; obtain ⟨tl₂, htl₂, hlen⟩ := ih htl₁ n₂
    refine ⟨r₂ :: tl₂, ?_, congrArg (· + 1) hlen⟩
    rw [List.mapM_cons]; exact lmBind_mpr ⟨r₂, n₂, hr₂, lmBind_mpr ⟨tl₂, n₂, htl₂, rfl⟩⟩
private theorem pure_anyOk {e₁ e₂ : LExpr} : LMAnyOk (pure e₁) (pure e₂) :=
  fun _ n₂ => ⟨e₂, n₂, rfl⟩
private theorem argAt_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (a : LcArg) (t : LcTy)
    {f₁ f₂ : LArg → LM LExpr} (hf : ∀ r₁ r₂, LMAnyOk (f₁ r₁) (f₂ r₂)) :
    LMAnyOk (argAt c₁ a t >>= f₁) (argAt c₂ a t >>= f₂) :=
  lmBind_anyOk (P := fun _ _ => True)
    (fun h n₂ => by obtain ⟨r₂, hr₂⟩ := argAt_ok_pair hc a t h n₂; exact ⟨r₂, hr₂, trivial⟩)
    fun _ => hf _ _
private theorem spillExtras_cat (rt : LArg) (i : Nat) (args : List (LArg × Ty)) :
    CAT0 (spillExtras rt i args) := by
  induction args generalizing i with
  | nil => exact (funext fun _ => rfl : spillExtras rt i [] = fun k => k) ▸ CAT0.id
  | cons p rest ih =>
    change CAT0 (fun k => spillExtras rt i (p :: rest) k); dsimp only [spillExtras]
    exact CAT0.comp (storeAt_cat p.2 p.1 rt (extraSlotOff i)) (ih (i + 1))
private theorem callFn_cat (rt : LArg) (sym : Sym) (args : List (LArg × Ty)) (ret : Ty) :
    CAT1 (fun k => spillExtras rt 0 (args.drop regArgs) <|
      call1 sym (i64 :: (args.take regArgs).map (·.2)) ret
        (rt :: (args.take regArgs).map (·.1)) k) :=
  ⟨fun k n e n' h => by
    obtain ⟨m, eg, m', hg⟩ := (spillExtras_cat rt 0 (args.drop regArgs)).1 _ n e n' h
    exact (call1_cat sym _ ret _).1 k m eg m' hg,
   fun hk => (spillExtras_cat rt 0 (args.drop regArgs)).2 ((call1_cat sym _ ret _).2 hk)⟩
private theorem callFn_anyOk (rt₁ rt₂ : LArg) (sym : Sym)
    {args₁ args₂ : List (LArg × Ty)} (hlen : args₁.length = args₂.length) (ret : Ty)
    {k₁ k₂ : LArg → LM LExpr} (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (callFn rt₁ sym args₁ ret k₁) (callFn rt₂ sym args₂ ret k₂) := by
  unfold callFn; rw [← hlen]
  exact ite_prop_anyOk (LMAnyOk.lfail _ _)
    (CAT1.toAnyOk (callFn_cat rt₁ sym args₁ ret) (callFn_cat rt₂ sym args₂ ret) hk)
private theorem readOnceCell_cat (rt : LArg) (slot : Nat)
    {build : (LArg → LM LExpr) → LM LExpr} (hb : CPS1Total build) :
    CAT1 (readOnceCell rt slot build) := by
  change CAT1 (fun k => readOnceCell rt slot build k); dsimp only [readOnceCell]
  exact CAT1.bind (loadAt_cat i64 rt (globalSlotOff slot)) fun g =>
    withJoin1_cat i64 fun lbl => LMTotal.bind_expr
      (hb fun r => call0_total _ _ [rt, r]
        (storeAt_total i64 r rt _ (LMTotal.pure (.jump lbl [i64] [r])))) fun ei =>
      op1_total .bool _ [g, imm64 0] fun z => LMTotal.pure (.jnz z ei (.jump lbl [i64] [g]))
private theorem readBigNatLit_cat (rt : LArg) (slot n : Nat) : CAT1 (readBigNatLit rt slot n) := by
  change CAT1 (fun k => readBigNatLit rt slot n k); dsimp only [readBigNatLit]
  exact readOnceCell_cat rt slot fun hk =>
    call1_total "lcnf_nat_alloc" [i64, i64] i64 _ fun p => storeFields_total p 16 _ (hk p)
private theorem readStrLit_cat (rt : LArg) (slot : Nat) (s : String) :
    CAT1 (readStrLit rt slot s) := by
  change CAT1 (fun k => readStrLit rt slot s k); dsimp only [readStrLit]
  exact readOnceCell_cat rt slot fun hk =>
    call1_total "lcnf_str_alloc" [i64, i64, i64] i64 _ fun p => storeFields_total p 32 _ (hk p)
private theorem readConst_cat (rt : LArg) (sym : Sym) (slot : Nat) :
    CAT1 (readConst rt sym slot) := by
  change CAT1 (fun k => readConst rt sym slot k); dsimp only [readConst]
  exact readOnceCell_cat rt slot (call1_total _ [i64] i64 [rt])
private theorem lowerReset_cat (c : LCtx) (n : Nat) (x : LArg) : CAT1 (lowerReset c n x) := by
  change CAT1 (fun k => lowerReset c n x k); dsimp only [lowerReset]
  refine withJoin1_cat i64 fun lbl => ?_
  have hdec : ∀ i, LMTotal (lowerReset.decFields c n x (fun r => .jump lbl [i64] [r]) i) := by
    intro i; induction i with
    | zero => exact LMTotal.pure _
    | succ i ih =>
      exact loadAt_total i64 x _ fun y => emitDec1_total c.rt y .tobject true
        (storeAt_total i64 (imm64 1) x _ ih)
  exact LMTotal.bind_expr (hdec n) fun eex =>
    LMTotal.bind_expr (emitDec1_total c.rt x .object false (LMTotal.pure _)) fun esh =>
      loadAt_total i32 x 0 fun rc => op1_total .bool _ [rc, imm 32 1] fun e =>
        LMTotal.pure (.jnz e eex esh)
private theorem lowerReuse_cat (c : LCtx) (x : LArg) (ci : LcCtor) (upd : Bool)
    (vs : List LArg) : CAT1 (lowerReuse c x ci upd vs) := by
  change CAT1 (fun k => lowerReuse c x ci upd vs k); dsimp only [lowerReuse]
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
private theorem lowerPapBody_cat (rt : LArg) (fid arity nargs : Nat) (vs : List LArg) :
    CAT1 (fun k =>
      allocObj rt (24 + 8 * nargs)
        (1 + (24 + 8 * nargs) * 2 ^ 32 + closureTag * 2 ^ 56) fun p =>
        storeAt i64 (imm64 fid) p 8 <| storeAt i32 (imm 32 (arity + nargs * 65536)) p 16 <|
        storeAt i32 (imm 32 0) p 20 <| storeFields p 24 vs (k p)) :=
  CAT1.bind0 (allocObj_cat rt _ _) fun p =>
    CAT0.comp (storeAt_cat i64 _ p 8) (CAT0.comp (storeAt_cat i32 _ p 16)
      (CAT0.comp (storeAt_cat i32 _ p 20) (storeFields_cat p 24 vs)))
private theorem boxVal_cat (rt : LArg) (t : LcTy) (x : LArg) :
    CAT1 (fun k => match t with
      | .uint64 | .usize | .float => boxU64 rt x k
      | .uint8 | .uint16 | .uint32 => convW t.width 64 x fun x64 => boxSmall x64 k
      | _ => k x) := by
  cases t with
  | uint64 | usize | float => exact boxU64_cat rt x
  | uint8 | uint16 | uint32 => exact CAT1.bind (convW_cat _ 64 x) boxSmall_cat
  | object | tobject | tagged | erased | void => exact CAT1.pure x
private theorem unboxVal_cat (ty : LcTy) (x : LArg) :
    CAT1 (fun k => match ty with
      | .uint64 | .usize | .float => loadAt i64 x 8 k
      | _ => lshr64 x (imm64 1) fun u => convW 64 ty.width u k) := by
  cases ty with
  | uint64 | usize | float => exact loadAt_cat i64 x 8
  | object | tobject | tagged | erased | void | uint8 | uint16 | uint32 =>
    exact CAT1.bind (op1_cat i64 (.lshr i64) [x, imm64 1]) (convW_cat 64 _)
private theorem isShared_cat (x : LArg) :
    CAT1 (fun k => loadAt i32 x 0 fun rc => cmpOp .ne 32 rc (imm 32 1) fun c => boolToU8 c k) :=
  CAT1.bind (loadAt_cat i32 x 0) fun rc =>
    CAT1.bind (op1_cat .bool (.cmp .ne i32) [rc, imm 32 1]) boolToU8_cat
public theorem lowerVal_anyOk (env : LEnv) {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂)
    (ty : LcTy) (v : LcVal) {k₁ k₂ : LArg → LM LExpr}
    (hk : ∀ r₁ r₂, LMAnyOk (k₁ r₁) (k₂ r₂)) :
    LMAnyOk (lowerVal env c₁ ty v k₁) (lowerVal env c₂ ty v k₂) := by
  cases v with
  | lit l =>
    cases l with
    | nat n =>
      dsimp only [lowerVal]; refine ite_prop_anyOk (hk _ _) ?_
      cases env.bigNatLits.lookup n with
      | none => exact LMAnyOk.lfail _ _
      | some slot =>
        exact CAT1.toAnyOk (readBigNatLit_cat c₁.rt slot n) (readBigNatLit_cat c₂.rt slot n) hk
    | scalar _ => exact hk _ _
    | str s =>
      dsimp only [lowerVal]
      cases env.strLits.lookup s with
      | none => exact LMAnyOk.lfail _ _
      | some slot =>
        exact CAT1.toAnyOk (readStrLit_cat c₁.rt slot s) (readStrLit_cat c₂.rt slot s) hk
  | erased => exact hk _ _
  | ap f as =>
    exact cvar_anyOk hc f fun _ _ _ =>
      lmBind_anyOk (mapM_ok_pair (argOwn_ok_pair hc) as) fun hlen =>
        callFn_anyOk c₁.rt c₂.rt _ (by rw [List.length_map, List.length_map,
          List.length_cons, List.length_cons, hlen]) i64 hk
  | ctor ci as =>
    dsimp only [lowerVal]
    exact ite_bool_anyOk (hk _ _) <|
      lmBind_anyOk (mapM_ok_pair (fun a => argAt_ok_pair hc a .tobject) as)
        fun {vs₁ vs₂} _ => CAT1.toAnyOk
          (CAT1.bind0 (allocObj_cat c₁.rt ci.byteSize _) fun p => storeFields_cat p 8 vs₁)
          (CAT1.bind0 (allocObj_cat c₂.rt ci.byteSize _) fun p => storeFields_cat p 8 vs₂) hk
  | oproj i x | uproj i x =>
    exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (loadAt_cat i64 xa₁ (8 + 8 * i)) (loadAt_cat i64 xa₂ (8 + 8 * i)) hk
  | sproj n off x =>
    exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (loadAt_cat ty.toTTy xa₁ (8 + 8 * n + off))
        (loadAt_cat ty.toTTy xa₂ (8 + 8 * n + off)) hk
  | fap f as =>
    dsimp only [lowerVal, lowerFap]
    cases env.decls.lookup f with
    | none =>
      exact lmBind_anyOk (mapM_ok_pair (argOwn_ok_pair hc) as) fun hlen =>
        externPrim_anyOk c₁.rt c₂.rt f hlen hk
    | some d =>
      refine ite_bool_anyOk ?_ (ite_bool_anyOk (LMAnyOk.lfail _ _) <|
          lmBind_anyOk (mapM_ok_pair (fun p {_ _ _} ha n₂ => by
              obtain ⟨v₁, _, hv₁, _⟩ := lmBind_mp ha
              obtain ⟨v₂, hv₂⟩ := argAt_ok_pair hc p.1 p.2.ty hv₁ n₂
              exact ⟨(v₂, p.2.ty.toTTy), lmBind_mpr ⟨v₂, n₂, hv₂, rfl⟩⟩)
            (as.zip d.params)) fun hlen => callFn_anyOk c₁.rt c₂.rt (mangleLc f) hlen d.retTy.toTTy
              fun r₁ r₂ => CAT1.toAnyOk (convW_cat d.retTy.width ty.width r₁)
                (convW_cat d.retTy.width ty.width r₂) hk)
      cases env.globals.lookup f with
      | none => exact LMAnyOk.lfail _ _
      | some slot =>
        exact CAT1.toAnyOk (readConst_cat c₁.rt (mangleLc f) slot)
          (readConst_cat c₂.rt (mangleLc f) slot) hk
  | pap f as =>
    dsimp only [lowerVal, lowerPap]
    cases env.funIds.lookup f with
    | none => exact LMAnyOk.lfail _ _
    | some fid =>
      cases env.decls.lookup f with
      | none => exact LMAnyOk.lfail _ _
      | some d =>
        exact lmBind_anyOk (mapM_ok_pair (argOwn_ok_pair hc) as) fun {vs₁ vs₂} _ =>
          CAT1.toAnyOk (lowerPapBody_cat c₁.rt fid d.params.length as.length vs₁)
            (lowerPapBody_cat c₂.rt fid d.params.length as.length vs₂) hk
  | reset n x => exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (lowerReset_cat c₁ n xa₁) (lowerReset_cat c₂ n xa₂) hk
  | reuse x ci upd as =>
    exact lmBind_anyOk (mapM_ok_pair (fun a => argAt_ok_pair hc a .tobject) as)
      fun {vs₁ vs₂} _ => cvar_anyOk hc x fun xa₁ xa₂ _ =>
        CAT1.toAnyOk (lowerReuse_cat c₁ xa₁ ci upd vs₁) (lowerReuse_cat c₂ xa₂ ci upd vs₂) hk
  | box t x => exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (boxVal_cat c₁.rt t xa₁) (boxVal_cat c₂.rt t xa₂) hk
  | unbox x => exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (unboxVal_cat ty xa₁) (unboxVal_cat ty xa₂) hk
  | isShared x => exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT1.toAnyOk (isShared_cat xa₁) (isShared_cat xa₂) hk

/-- Pairwise `LMAnyOk` across `cases` alternatives. -/
@[expose] public def AltsAnyOk : List (LcPat × LM LExpr) → List (LcPat × LM LExpr) → Prop
  | [], [] => True
  | (p₁, b₁) :: r₁, (p₂, b₂) :: r₂ => p₁ = p₂ ∧ LMAnyOk b₁ b₂ ∧ AltsAnyOk r₁ r₂
  | _, _ => False
private theorem AltsAnyOk.filter (f : LcPat → Bool) {as₁ as₂ : List (LcPat × LM LExpr)}
    (h : AltsAnyOk as₁ as₂) :
    AltsAnyOk (as₁.filter fun p => f p.1) (as₂.filter fun p => f p.1) := by
  induction as₁ generalizing as₂ with
  | nil => cases as₂ with | nil => trivial | cons _ _ => exact False.elim h
  | cons a₁ r₁ ih =>
    cases as₂ with
    | nil => exact False.elim h
    | cons a₂ r₂ =>
      obtain ⟨hp, hb, hr⟩ := h; dsimp only [List.filter]; rw [hp]
      cases f a₂.1 with | false => exact ih hr | true => exact ⟨hp, hb, ih hr⟩
private theorem AltsAnyOk.append {xs₁ xs₂ ys₁ ys₂ : List (LcPat × LM LExpr)}
    (hx : AltsAnyOk xs₁ xs₂) (hy : AltsAnyOk ys₁ ys₂) : AltsAnyOk (xs₁ ++ ys₁) (xs₂ ++ ys₂) := by
  induction xs₁ generalizing xs₂ with
  | nil => cases xs₂ with | nil => exact hy | cons _ _ => exact False.elim hx
  | cons a₁ r₁ ih =>
    cases xs₂ with | nil => exact False.elim hx | cons a₂ r₂ => exact ⟨hx.1, hx.2.1, ih hx.2.2⟩
private theorem dispatchAlts_anyOk (tag₁ tag₂ : LArg) (w : Nat)
    {as₁ as₂ : List (LcPat × LM LExpr)} (h : AltsAnyOk as₁ as₂) :
    LMAnyOk (dispatchAlts tag₁ w as₁) (dispatchAlts tag₂ w as₂) := by
  induction as₁ generalizing as₂ with
  | nil => cases as₂ with | nil => exact pure_anyOk | cons _ _ => exact False.elim h
  | cons a₁ r₁ ih =>
    cases as₂ with | nil => exact False.elim h | cons a₂ r₂ =>
      obtain ⟨hp, hb, hr⟩ := h
      cases r₁ with
      | nil => cases r₂ with | nil => exact hb | cons _ _ => exact False.elim hr
      | cons _ _ =>
        cases r₂ with | nil => exact False.elim hr | cons _ _ =>
          cases a₁ with | mk p₁ _ => cases a₂ with | mk p₂ _ =>
          dsimp only at hp; subst hp
          cases p₁ with
          | dflt => exact hb
          | ctor ci _ =>
            dsimp only [dispatchAlts]
            exact CAT1.toAnyOk (op1_cat .bool (.cmp .eq (.bits w)) [tag₁, imm w ci])
              (op1_cat .bool (.cmp .eq (.bits w)) [tag₂, imm w ci])
              fun _ _ => lmBind2_pure_anyOk hb (ih hr)
private theorem casesTagScalar_cat (xa : LArg) :
    CAT1 (fun k => isScalarObj xa fun s => withJoin1 i64 k fun j => do
      let ptr ← loadAt i8 xa 7 fun t8 => convW 8 64 t8 fun t => pure (j t)
      let sc ← lshr64 xa (imm64 1) fun t => pure (j t)
      pure (.jnz s sc ptr)) :=
  CAT1.bind (isScalarObj_cat xa) fun s => withJoin1_cat i64 fun lbl =>
    LMTotal.bind_expr (loadAt_total i8 xa 7 fun t8 => convW_total 8 64 t8 fun t =>
      LMTotal.pure (.jump lbl [i64] [t])) fun ep =>
    LMTotal.bind_expr (op1_total i64 _ _ fun t => LMTotal.pure (.jump lbl [i64] [t]))
      fun es => LMTotal.pure (.jnz s es ep)
private theorem lowerCasesBody_anyOk (xa₁ xa₂ : LArg) (xt : LcTy)
    {s₁ s₂ : List (LcPat × LM LExpr)} (hs : AltsAnyOk s₁ s₂) :
    LMAnyOk (lowerCasesBody xa₁ xt s₁) (lowerCasesBody xa₂ xt s₂) := by
  cases s₁ with
  | nil => cases s₂ with | nil => exact pure_anyOk | cons _ _ => exact False.elim hs
  | cons _ r₁ =>
    cases s₂ with | nil => exact False.elim hs | cons _ r₂ =>
      cases r₁ with
      | nil => cases r₂ with | nil => exact hs.2.1 | cons _ _ => exact False.elim hs.2.2
      | cons _ _ =>
        cases r₂ with | nil => exact False.elim hs.2.2 | cons _ _ =>
          dsimp only [lowerCasesBody]
          exact ite_bool_anyOk (dispatchAlts_anyOk xa₁ xa₂ xt.width hs) <|
            ite_bool_anyOk (CAT1.toAnyOk (loadAt_cat i8 xa₁ 7) (loadAt_cat i8 xa₂ 7)
              fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 8 hs) <|
            ite_bool_anyOk (CAT1.toAnyOk (op1_cat i64 (.lshr i64) [xa₁, imm64 1])
              (op1_cat i64 (.lshr i64) [xa₂, imm64 1])
              fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 64 hs) <|
            CAT1.toAnyOk (casesTagScalar_cat xa₁) (casesTagScalar_cat xa₂)
              fun t₁ t₂ => dispatchAlts_anyOk t₁ t₂ 64 hs
public theorem lowerCases_anyOk {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂) (x : Nat)
    {alts₁ alts₂ : List (LcPat × LM LExpr)} (halts : AltsAnyOk alts₁ alts₂) :
    LMAnyOk (lowerCases c₁ x alts₁) (lowerCases c₂ x alts₂) := by
  rw [lowerCases_eq, lowerCases_eq]
  exact cvar_anyOk hc x fun xa₁ xa₂ xt => lowerCasesBody_anyOk xa₁ xa₂ xt
    (AltsAnyOk.append (halts.filter isCtorPat) (halts.filter fun p => !isCtorPat p))
private theorem selfTailJump_let_cases (x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode) :
    (∃ f as, v = .fap f as) ∨ ∀ c, selfTailJump? c (.let_ x ty v k) = none := by
  cases v with | fap f as => exact .inl ⟨f, as, rfl⟩ | _ => exact .inr fun _ => rfl
private theorem lowerLet_anyOk {env : LEnv} {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂)
    (x : Nat) (ty : LcTy) (v : LcVal) (k : LcCode)
    (hval : LMAnyOk (lowerVal env c₁ ty v fun r => lowerCode env (c₁.bind x r ty) k)
                    (lowerVal env c₂ ty v fun r => lowerCode env (c₂.bind x r ty) k)) :
    LMAnyOk (lowerCode env c₁ (.let_ x ty v k)) (lowerCode env c₂ (.let_ x ty v k)) := by
  dsimp only [lowerCode]
  rcases selfTailJump_let_cases x ty v k with ⟨f, as, rfl⟩ | hnone
  · unfold selfTailJump?; have hls := hc.2.2.2.1
    cases hl₁ : c₁.loop? with
    | none =>
      cases hl₂ : c₂.loop? with | none => exact @hval | some _ => rw [hl₁, hl₂] at hls; cases hls
    | some _ =>
      cases hl₂ : c₂.loop? with | none => rw [hl₁, hl₂] at hls; cases hls | some _ =>
        dsimp only; rw [hc.1, hc.2.2.1]
        cases isSelfTail c₂.fn c₂.params.length (.let_ x ty (.fap f as) k) with
        | false =>
          rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact @hval
        | true =>
          rw [ite_eq_left rfl, ite_eq_left rfl]; dsimp only; intro _ _ _ h
          exact lmBind_anyOk (mapM_ok_pair (fun p => argAt_ok_pair hc p.1 p.2) (as.zip c₂.params))
            (fun _ => pure_anyOk) h
  · rw [hnone c₁, hnone c₂]; exact @hval
private theorem mapM_freshVar_params (ps : List LcParam) :
    (ps.mapM fun p => freshVar p.ty.toTTy) = (ps.map (·.ty.toTTy)).mapM freshVar := by
  induction ps with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.mapM_cons, ih]
private theorem lowerJp_anyOk {env : LEnv} {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂)
    (j : Nat) (ps : List LcParam) (b k : LcCode)
    (hb : ∀ {c₁' c₂' : LCtx}, LCtxSameTypes c₁' c₂' →
      LMAnyOk (lowerCode env c₁' b) (lowerCode env c₂' b))
    (hk : ∀ {c₁' c₂' : LCtx}, LCtxSameTypes c₁' c₂' →
      LMAnyOk (lowerCode env c₁' k) (lowerCode env c₂' k)) :
    LMAnyOk (lowerCode env c₁ (.jp j ps b k)) (lowerCode env c₂ (.jp j ps b k)) :=
  fun {n₁ _ _} h n₂ => by
  dsimp only [lowerCode] at h ⊢
  let ts := ps.map (·.ty.toTTy); have hpvs_eq := mapM_freshVar_params ps
  have hfr (g : Nat → LM LExpr) (n : Nat) : (fresh >>= g).run n = (g n).run (n + 1) := rfl
  rw [hfr] at h; rw [hfr]; rw [hpvs_eq] at h ⊢
  have hstep (n : Nat) (g : List LVar → LM LExpr) :
      (ts.mapM freshVar >>= g).run n = (g (mkFreshVars ts n)).run (n + ts.length) := by
    dsimp only [StateT.run, Bind.bind, StateT.bind, Except.bind]
    rw [show ts.mapM freshVar n = .ok (mkFreshVars ts n, n + ts.length) from mapM_freshVar_run ts n]
  rw [hstep (n₁ + 1)] at h; rw [hstep (n₂ + 1)]
  have hc' : LCtxSameTypes { c₁ with jps := (j, n₁, ps.map (·.ty)) :: c₁.jps }
      { c₂ with jps := (j, n₂, ps.map (·.ty)) :: c₂.jps } :=
    ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, fun j₀ l₁ ts₀ hj => by
      dsimp only [List.lookup] at hj ⊢; cases hjj : j₀ == j with
      | false => rw [hjj] at hj; exact hc.2.2.2.2.2 j₀ l₁ ts₀ hj
      | true => rw [hjj] at hj; injection hj with hp'; exact ⟨n₂, by rw [(Prod.mk.inj hp').2]⟩⟩
  have hlen (m : Nat) : ((mkFreshVars ts m).map vArg).length = ps.length := by
    rw [List.length_map, mkFreshVars_length, List.length_map]
  exact lmBind2_pure_anyOk (hb (hc'.bindAll ps (hlen (n₁ + 1)) (hlen (n₂ + 1)))) (hk hc') h
    (n₂ + 1 + ts.length)
private theorem lowerJmp_anyOk {env : LEnv} {c₁ c₂ : LCtx} (hc : LCtxSameTypes c₁ c₂)
    (j : Nat) (as : List LcArg) :
    LMAnyOk (lowerCode env c₁ (.jmp j as)) (lowerCode env c₂ (.jmp j as)) := by
  dsimp only [lowerCode]; cases hj₁ : c₁.jps.lookup j with
  | none => exact LMAnyOk.lfail _ _
  | some p =>
    obtain ⟨lbl₂, hj₂⟩ := hc.2.2.2.2.2 j p.1 p.2 hj₁; rw [hj₂]
    exact ite_bool_anyOk (LMAnyOk.lfail _ _) <|
      lmBind_anyOk (mapM_ok_pair (fun q => argAt_ok_pair hc q.1 q.2) (as.zip p.2))
        fun _ => pure_anyOk
mutual
/-- Compile-time `.ok` transfer of `lowerCode` across any two `LCtxSameTypes` contexts. -/
public theorem lowerCode_sameTypes_ok (env : LEnv) :
    ∀ (code : LcCode) {c₁ c₂ : LCtx},
      LCtxSameTypes c₁ c₂ → LMAnyOk (lowerCode env c₁ code) (lowerCode env c₂ code) := by
  intro code c₁ c₂ hc; cases code with
  | let_ x ty v k =>
    exact lowerLet_anyOk hc x ty v k (lowerVal_anyOk env hc ty v fun r₁ r₂ =>
      lowerCode_sameTypes_ok env k (hc.bind x ty r₁ r₂))
  | jp j ps b k =>
    exact lowerJp_anyOk hc j ps b k (fun hc' => lowerCode_sameTypes_ok env b hc')
      (fun hc' => lowerCode_sameTypes_ok env k hc')
  | jmp j as => exact lowerJmp_anyOk hc j as
  | cases x alts => exact lowerCases_anyOk hc x (lowerAlts_sameTypes_ok env alts hc)
  | ret a =>
    change LMAnyOk (argAt c₁ a c₁.retTy >>= _) (argAt c₂ a c₂.retTy >>= _)
    rw [hc.2.1]; exact argAt_anyOk hc a c₂.retTy fun _ _ => pure_anyOk
  | unreach => exact fun _ n₂ => ⟨_, n₂, rfl⟩
  | oset x i y k =>
    exact cvar_anyOk hc x fun xa₁ xa₂ _ => argAt_anyOk hc y .tobject fun ya₁ ya₂ =>
      CAT0.toAnyOk (storeAt_cat i64 ya₁ xa₁ (8 + 8 * i))
        (storeAt_cat i64 ya₂ xa₂ (8 + 8 * i)) (lowerCode_sameTypes_ok env k hc)
  | uset x i y k =>
    exact cvar_anyOk hc y fun ya₁ ya₂ _ => cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (storeAt_cat i64 ya₁ xa₁ (8 + 8 * i))
        (storeAt_cat i64 ya₂ xa₂ (8 + 8 * i)) (lowerCode_sameTypes_ok env k hc)
  | sset x n o y t k =>
    exact argAt_anyOk hc (.var y) t fun ya₁ ya₂ =>
      cvar_anyOk hc x fun xa₁ xa₂ _ => CAT0.toAnyOk (storeAt_cat t.toTTy ya₁ xa₁ (8 + 8 * n + o))
        (storeAt_cat t.toTTy ya₂ xa₂ (8 + 8 * n + o)) (lowerCode_sameTypes_ok env k hc)
  | setTag x cidx k =>
    exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (storeAt_cat i8 (imm 8 cidx) xa₁ 7)
        (storeAt_cat i8 (imm 8 cidx) xa₂ 7) (lowerCode_sameTypes_ok env k hc)
  | inc x n chk k =>
    exact cvar_anyOk hc x fun xa₁ xa₂ xt =>
      CAT0.toAnyOk (emitInc_cat xa₁ xt n chk) (emitInc_cat xa₂ xt n chk)
        (lowerCode_sameTypes_ok env k hc)
  | dec x n chk k =>
    exact cvar_anyOk hc x fun xa₁ xa₂ xt =>
      CAT0.toAnyOk (emitDec_cat c₁.rt xa₁ xt n chk) (emitDec_cat c₂.rt xa₂ xt n chk)
        (lowerCode_sameTypes_ok env k hc)
  | del x k =>
    exact cvar_anyOk hc x fun xa₁ xa₂ _ =>
      CAT0.toAnyOk (call0_cat "lcnf_free_obj" [i64, i64] [c₁.rt, xa₁])
        (call0_cat "lcnf_free_obj" [i64, i64] [c₂.rt, xa₂]) (lowerCode_sameTypes_ok env k hc)
private theorem lowerAlts_sameTypes_ok (env : LEnv) :
    ∀ (alts : List (LcPat × LcCode)) {c₁ c₂ : LCtx},
      LCtxSameTypes c₁ c₂ → AltsAnyOk (lowerAlts env c₁ alts) (lowerAlts env c₂ alts) := by
  intro alts c₁ c₂ hc; cases alts with
  | nil => trivial
  | cons a r => exact ⟨rfl, lowerCode_sameTypes_ok env a.2 hc, lowerAlts_sameTypes_ok env r hc⟩
end

end LeanQbe.T.LeanLCNF.Passes.Control
