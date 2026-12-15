module

public import LeanQbe.T.FoldLemmas0
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit
import LeanQbe.T.FoldSimpKit

/-!
# Correctness of `fold` — Part 1 (`simpProv?`, `foldRewrite`, and `foldEmitCore` WP)

Provenance elimination (`OpRel.simpProv?_sound`), output rewrite (`OpRel.foldRewrite_wp`),
and 2-result carry/borrow/wide-multiply idiom promotion (`OpRel.foldEmitCore_wp`) WP soundness.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

/-! ## Compact control-flow and `OpCode` eliminators -/

private theorem ite_some_eq_some {α : Type _} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) : b = true ∧ x = y := by
  cases b with | true => exact ⟨rfl, Option.some.inj h⟩ | false => cases h

private theorem ite_opt_eq_some {α : Type _} {b : Bool} {e : Option α} {y : α}
    (h : (if b = true then e else none) = some y) : b = true ∧ e = some y := by
  cases b with | true => exact ⟨rfl, h⟩ | false => cases h

private theorem dite_some_eq_some {α : Type _} {P : Prop} [Decidable P] {f : P → α} {y : α}
    (h : (if hp : P then some (f hp) else none) = some y) : ∃ hp : P, f hp = y := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, Option.some.inj h⟩
  · rw [dite_eq_right hp] at h; cases h

private theorem dite_opt_eq_some {α : Type _} {P : Prop} [Decidable P] {f : P → Option α} {y : α}
    (h : (if hp : P then f hp else none) = some y) : ∃ hp : P, f hp = some y := by
  by_cases hp : P
  · rw [dite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [dite_eq_right hp] at h; cases h

private theorem trel1 {V₁ V₂ : Ty → Type} {R : ∀ t, V₁ t → V₂ t → Prop} {t : Ty}
    {a₁ : V₁ t} {a₂ : V₂ t} (h : TRel (as := [t]) R (a₁, ()) (a₂, ())) : R t a₁ a₂ := by
  cases h with | cons ha _ => exact ha

private theorem trel2' {V₁ V₂ : Ty → Type} {R : ∀ t, V₁ t → V₂ t → Prop} {t₁ t₂ : Ty}
    {a₁ : V₁ t₁} {b₁ : V₁ t₂} {a₂ : V₂ t₁} {b₂ : V₂ t₂}
    (h : TRel (as := [t₁, t₂]) R (a₁, b₁, ()) (a₂, b₂, ())) : R t₁ a₁ a₂ ∧ R t₂ b₁ b₂ := by
  cases h with | cons ha h' => cases h' with | cons hb _ => exact ⟨ha, hb⟩

private theorem trel3' {V₁ V₂ : Ty → Type} {R : ∀ t, V₁ t → V₂ t → Prop} {t₁ t₂ t₃ : Ty}
    {a₁ : V₁ t₁} {b₁ : V₁ t₂} {c₁ : V₁ t₃} {a₂ : V₂ t₁} {b₂ : V₂ t₂} {c₂ : V₂ t₃}
    (h : TRel (as := [t₁, t₂, t₃]) R (a₁, b₁, c₁, ()) (a₂, b₂, c₂, ())) :
    R t₁ a₁ a₂ ∧ R t₂ b₁ b₂ ∧ R t₃ c₁ c₂ := by
  cases h with | cons ha h' => cases h' with | cons hb h'' => cases h'' with | cons hc _ =>
    exact ⟨ha, hb, hc⟩

private theorem argKeyGood_pair_eq {ρ : FEnv} {b n : Nat}
    {u w u' w' : Arg Val (.bits n)} {uk wk uk' wk' : FKey (.bits n)}
    (hu : ArgKeyGood ρ b u uk) (hw : ArgKeyGood ρ b w wk)
    (hu' : ArgKeyGood ρ b u' uk') (hw' : ArgKeyGood ρ b w' wk')
    (huk : (uk == uk') = true) (hwk : (wk == wk') = true) :
    u'.val = u.val ∧ w'.val = w.val :=
  ⟨hu'.eq_of_beq hu (by rw [eq_of_beq huk]; exact beq_self_eq_true _),
   hw'.eq_of_beq hw (by rw [eq_of_beq hwk]; exact beq_self_eq_true _)⟩

private theorem opCode_simpProv_cases {sig ts : List Ty} (code : OpCode sig ts)
    {P : {sig ts : List Ty} → OpCode sig ts → Prop}
    (hNot : ∀ t, P (.not t)) (hBswap : ∀ t, P (.bswap t)) (hRbit : ∀ t, P (.rbit t))
    (hTrunc : ∀ m n, P (.trunc m n)) (hCmpBits : ∀ o n, P (.cmp o (.bits n) .bool rfl))
    (hOrBool : P (.or .bool))
    (hOther : ∀ {sig ts} (c : OpCode sig ts),
      (∀ args : Tup (Arg (FVal Val)) sig, ({ code := c, args := args } : Op _ ts).simpProv? = none)
        → P c) : P code := by
  cases code with
  | not t => exact hNot t | bswap t => exact hBswap t | rbit t => exact hRbit t
  | trunc m n => exact hTrunc m n
  | cmp o t m h => subst h; cases t with
    | bits n => exact hCmpBits o n | _ => exact hOther _ fun _ => rfl
  | or t => cases t with | bool => exact hOrBool | _ => exact hOther _ fun _ => rfl
  | _ => exact hOther _ fun _ => rfl

private theorem opCode_foldRewrite_cases {sig ts : List Ty} (code : OpCode sig ts)
    {P : {sig ts : List Ty} → OpCode sig ts → Prop}
    (hCmpBits : ∀ o n, P (.cmp o (.bits n) .bool rfl))
    (hCmpOther : ∀ o t m (h : m = t.mask), (∀ n, t ≠ .bits n) →
      (∀ a b, ({ code := .cmp o t m h, args := (a, b, ()) } : Op (FVal Val) [m]).foldRewrite =
        if !t.hasFloat && a.fout.imm?.isSome && b.fout.imm?.isNone then
          op2 (.cmp o.swap t m h) b.fout a.fout else op2 (.cmp o t m h) a.fout b.fout) →
      (∀ a b next xs, ({ code := .cmp o t m h, args := (a, b, ()) } : Op (FVal Val) [m]).foldWrap
        next xs = freshFVals [m] xs next) → P (.cmp o t m h))
    (hSelBool : P (.select .bool)) (hSelBits : ∀ n, P (.select (.bits n)))
    (hOfBool : ∀ n, P (.ofBool n)) (hAndBits : ∀ n, P (.and (.bits n)))
    (hLshrBits : ∀ n, P (.lshr (.bits n))) (hShlBits : ∀ n, P (.shl (.bits n)))
    (hMulBits : ∀ n, P (.mul (.bits n))) (hAddBits : ∀ n, P (.add (.bits n)))
    (hSubBits : ∀ n, P (.sub (.bits n))) (hSext : ∀ m n, P (.sext m n))
    (hZext : ∀ m n, P (.zext m n)) (hTrunc : ∀ m n, P (.trunc m n))
    (hNot : ∀ t, P (.not t)) (hBswap : ∀ t, P (.bswap t)) (hRbit : ∀ t, P (.rbit t))
    (hOther : ∀ {sig ts} (c : OpCode sig ts),
      (∀ args : Tup (Arg (FVal Val)) sig, ({ code := c, args := args } : Op _ ts).foldRewrite =
        ({ code := c, args := tupMapArg (fun _ => Arg.fout) args } : Op Val ts).rewrite) →
      (∀ (args : Tup (Arg (FVal Val)) sig) next xs,
        ({ code := c, args := args } : Op _ ts).foldWrap next xs = freshFVals ts xs next) →
      P c) : P code := by
  cases code with
  | cmp o t m h => subst h; cases t with
    | bits n => exact hCmpBits o n
    | _ => exact hCmpOther o _ _ rfl (fun _ hc => by cases hc) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  | select t => cases t with
    | bool => exact hSelBool | bits n => exact hSelBits n
    | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | ofBool n => exact hOfBool n
  | and t => cases t with
    | bits n => exact hAndBits n | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | lshr t => cases t with
    | bits n => exact hLshrBits n | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | shl t => cases t with
    | bits n => exact hShlBits n | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | mul t => cases t with
    | bits n => exact hMulBits n | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | add t => cases t with
    | bits n => exact hAddBits n | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | sub t => cases t with
    | bits n => exact hSubBits n | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)
  | sext m n => exact hSext m n | zext m n => exact hZext m n | trunc m n => exact hTrunc m n
  | not t => exact hNot t | bswap t => exact hBswap t | rbit t => exact hRbit t
  | _ => exact hOther _ (fun _ => rfl) (fun _ _ _ => rfl)

private theorem opCode_idiomEmit_cases {sig ts : List Ty} (code : OpCode sig ts)
    {P : {sig ts : List Ty} → OpCode sig ts → Prop}
    (hOrBits : ∀ n, P (.or (.bits n))) (hOrBool : P (.or .bool))
    (hAddBits : ∀ n, P (.add (.bits n))) (hSubBits : ∀ n, P (.sub (.bits n)))
    (hCmpBits : ∀ o n, P (.cmp o (.bits n) .bool rfl))
    (hOther : ∀ {sig ts} (c : OpCode sig ts),
      (∀ (args : Tup (Arg (FVal Val)) sig) next want2,
        ({ code := c, args := args } : Op _ ts).idiomEmit? next want2 = none) → P c) : P code := by
  cases code with
  | or t => cases t with
    | bits n => exact hOrBits n | bool => exact hOrBool | _ => exact hOther _ fun _ _ _ => rfl
  | add t => cases t with | bits n => exact hAddBits n | _ => exact hOther _ fun _ _ _ => rfl
  | sub t => cases t with | bits n => exact hSubBits n | _ => exact hOther _ fun _ _ _ => rfl
  | cmp o t m h => subst h; cases t with
    | bits n => exact hCmpBits o n | _ => exact hOther _ fun _ _ _ => rfl
  | _ => exact hOther _ fun _ _ _ => rfl

/-! ## Provenance elimination (`Op.simpProv?`) and rewrite soundness (`Op.foldEmitCore`) -/

private theorem simpProv_inv_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {t : Ty} (k : InvKind) (hok : invOpOk k t) {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) {iv : UnInv Val t} (hinv : a₁.finv = some iv)
    (hk : (iv.kind == k) = true) {P : Tup Val [t] → Prop} (hw : P (invOpVal k t a₂.val, ())) :
    ∃ xs, P xs ∧ FGood ρ b (Tup.zip (⟨iv.src, iv.srcKey, .none, none, .none⟩, ()) xs ++ G) := by
  have hgood := ha.finv_good hG; rw [hinv] at hgood
  obtain ⟨_, hv, hsk, hflt⟩ := hgood
  have hv' : invOpVal k t a₂.val = iv.src.val := by
    rw [hv, eq_of_beq hk]; exact invOpVal_invol k t hok iv.src.val
  exact ⟨(invOpVal k t a₂.val, ()), hw,
    hG.cons ⟨hv'.symm, hv' ▸ hsk, hflt, ExtDefGood.none, trivial, IdiomDefGood.none⟩⟩

private theorem addcSum_ult_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) {y₁ : Arg (FVal Val) (.bits n)} {s₂ y₂ : Arg Val (.bits n)}
    (hy : ArgRel G (.bits n) y₁ y₂)
    {x y : Arg Val (.bits n)} {xk yk : FKey (.bits n)} {cout : Arg Val .bool} {coutk : FKey .bool}
    (hfi : BitsIdiomGood ρ b (.addcSum x y xk yk cout coutk) s₂.val)
    (hcond : (y₁.fkey == xk || y₁.fkey == yk) = true) :
    FValGood ρ b ⟨cout, coutk, .none, none, .carry1 n x y xk yk⟩ (s₂.val.ult y₂.val) := by
  rcases hfi with ⟨hvs, hcout, hxk, hyk, hck⟩
  have hyk' := hy.argKeyGood hG
  have hy_eq := hy.fout_val hG
  have hev : s₂.val.ult y₂.val = cout.val := by
    rcases Bool.or_eq_true_iff.mp hcond with hyx | hyy
    · rw [hvs, hy_eq.symm.trans (hyk'.eq_of_beq hxk hyx), ult_add_left_eq_carry, hcout]
    · rw [hvs, hy_eq.symm.trans (hyk'.eq_of_beq hyk hyy), ult_add_right_eq_carry, hcout]
  exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial,
    ⟨hev.trans hcout, hxk, hyk⟩⟩

private theorem addcSum_eq0_sound {ρ : FEnv} {b n : Nat} (hpos : 0 < n) {sv : BitVec n}
    {x y : Arg Val (.bits n)} {xk yk : FKey (.bits n)} {cout : Arg Val .bool} {coutk : FKey .bool}
    (hfi : BitsIdiomGood ρ b (.addcSum x y xk yk cout coutk) sv)
    (h1 : (yk == .imm 1#n || xk == .imm 1#n) = true) :
    FValGood ρ b ⟨cout, coutk, .none, none, .carry1 n x y xk yk⟩ (sv == 0#n) := by
  rcases hfi with ⟨hvs, hcout, hxk, hyk, hck⟩
  have hev : (sv == 0#n) = cout.val := by
    rw [hvs, hcout]
    rcases Bool.or_eq_true_iff.mp h1 with hy1 | hx1
    · have hyval : y.val = 1#n := hyk.1.symm.trans (by rw [eq_of_beq hy1]; rfl)
      rw [hyval, beq_add_one_zero_eq_carry hpos]
    · have hxval : x.val = 1#n := hxk.1.symm.trans (by rw [eq_of_beq hx1]; rfl)
      rw [hxval, BitVec.add_comm, beq_add_one_zero_eq_carry hpos, Nat.add_comm]
  exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial,
    ⟨hev.trans hcout, hxk, hyk⟩⟩

private theorem simpProvCarryCmp?_ult_inv {n : Nat} {a b : Arg (FVal Val) (.bits n)}
    {fv : FVal Val .bool} (hp : simpProvCarryCmp? .ult n a b = some fv) :
    ∃ x y xk yk cout coutk, a.fidiom = .addcSum x y xk yk cout coutk ∧
      (b.fkey == xk || b.fkey == yk) = true ∧
      fv = ⟨cout, coutk, .none, none, .carry1 n x y xk yk⟩ := by
  dsimp only [simpProvCarryCmp?] at hp
  generalize a.fidiom = fa at hp ⊢
  cases fa with
  | addcSum x y xk yk cout coutk =>
    dsimp only at hp; obtain ⟨hc, rfl⟩ := ite_some_eq_some hp
    exact ⟨x, y, xk, yk, cout, coutk, rfl, hc, rfl⟩
  | _ => cases hp

private theorem simpProvCarryCmp?_eq_side {n : Nat} {a : Arg (FVal Val) (.bits n)}
    {fv : FVal Val .bool}
    (hp : simpProvCarryCmp? .eq n a (.var ⟨.imm 0#n, .imm 0#n, .none, none,
      (.none : BitsIdiom Val n)⟩) = some fv) :
    0 < n ∧ ∃ x y xk yk cout coutk, a.fidiom = .addcSum x y xk yk cout coutk ∧
      (yk == .imm 1#n || xk == .imm 1#n) = true ∧
      fv = ⟨cout, coutk, .none, none, .carry1 n x y xk yk⟩ := by
  let b0 : Arg (FVal Val) (.bits n) := .var ⟨.imm 0#n, .imm 0#n, .none, none, .none⟩
  change simpProvCarryCmp? .eq n a b0 = some fv at hp
  dsimp only [simpProvCarryCmp?] at hp
  obtain ⟨hpos, hp⟩ := dite_opt_eq_some hp
  have h0 : (b0.fout.imm? == some 0#n) = true := beq_self_eq_true _
  rw [h0, ite_eq_left rfl] at hp
  generalize a.fidiom = fa at hp ⊢
  cases fa with
  | addcSum x y xk yk cout coutk =>
    dsimp only at hp; obtain ⟨h1, rfl⟩ := ite_some_eq_some hp
    exact ⟨hpos, x, y, xk, yk, cout, coutk, rfl, h1, rfl⟩
  | _ => cases hp

private theorem simpProvCarryCmp_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {fv : FVal Val .bool} (hp : simpProvCarryCmp? o n a₁ b₁ = some fv) :
    FValGood ρ b fv (o.evalBits a₂.val b₂.val) := by
  cases o with
  | ult =>
    obtain ⟨_, _, _, _, _, _, hfi, hc, rfl⟩ := simpProvCarryCmp?_ult_inv hp
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG; rw [hfi] at hai
    exact addcSum_ult_sound hG hb hai hc
  | ugt =>
    obtain ⟨_, _, _, _, _, _, hfi, hc, rfl⟩ := simpProvCarryCmp?_ult_inv hp
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG; rw [hfi] at hbi
    exact addcSum_ult_sound hG ha hbi hc
  | eq =>
    dsimp only [simpProvCarryCmp?] at hp; obtain ⟨hpos, hp⟩ := dite_opt_eq_some hp
    cases hbz : (b₁.fout.imm? == some 0#n) with
    | true =>
      rw [hbz, ite_eq_left rfl] at hp
      have hp' : simpProvCarryCmp? .eq n a₁ (.var ⟨.imm 0#n, .imm 0#n, .none, none,
          (.none : BitsIdiom Val n)⟩) = some fv := by
        dsimp only [simpProvCarryCmp?]; rw [dite_eq_left hpos]; exact hp
      obtain ⟨_, _, _, _, _, _, _, hfi, h1, rfl⟩ := simpProvCarryCmp?_eq_side hp'
      have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG; rw [hfi] at hai
      have h := addcSum_eq0_sound hpos hai h1
      rwa [← hb.fout_imm?_val hG (eq_of_beq hbz)] at h
    | false =>
      rw [hbz, ite_eq_right Bool.false_ne_true] at hp
      obtain ⟨haz, hp⟩ := ite_opt_eq_some hp
      have hp' : simpProvCarryCmp? .eq n b₁ (.var ⟨.imm 0#n, .imm 0#n, .none, none,
          (.none : BitsIdiom Val n)⟩) = some fv := by
        dsimp only [simpProvCarryCmp?]; rw [dite_eq_left hpos]; exact hp
      obtain ⟨_, _, _, _, _, _, _, hfi, h1, rfl⟩ := simpProvCarryCmp?_eq_side hp'
      have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG; rw [hfi] at hbi
      have h := addcSum_eq0_sound hpos hbi h1
      rw [← ha.fout_imm?_val hG (eq_of_beq haz), Bool.beq_comm] at h; exact h
  | _ => cases hp

private theorem chainFlag2_or_dir {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {x₁ : Arg (FVal Val) .bool} {x₂ y₂ : Arg Val .bool} (hx : ArgRel G .bool x₁ x₂)
    {c1Key : FKey .bool} {cout : Arg Val .bool} {coutKey : FKey .bool}
    (hyg : BoolIdiomGood ρ b (.chainFlag2 c1Key cout coutKey) y₂.val)
    (hxeq : (x₁.fkey == c1Key) = true) :
    FValGood ρ b ⟨cout, coutKey, .none, none, .none⟩ (x₂.val || y₂.val) := by
  rcases hyg with ⟨hor, _, hck⟩
  have hxv : x₂.val = c1Key.fev ρ := (hx.fkey_ev hG).symm.trans (by rw [eq_of_beq hxeq])
  have hev : (x₂.val || y₂.val) = cout.val := by rw [hxv]; exact hor
  exact ⟨hev.symm, hck.1.trans hev.symm, hck.2, ExtDefGood.none, trivial, IdiomDefGood.none⟩

private theorem simpProvBoolOr_none_rhs {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂) {fv : FVal Val .bool}
    (hp : simpProvBoolOr? a₁ (.var ⟨b₁.fout, b₁.fkey, .none, none, .none⟩) = some fv) :
    FValGood ρ b fv (a₂.val || b₂.val) := by
  dsimp only [simpProvBoolOr?] at hp
  have hag : BoolIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize a₁.fidiom = fa at hag hp
  cases fa with
  | chainFlag2 _ _ _ =>
    dsimp only at hp; obtain ⟨hbeq, rfl⟩ := ite_some_eq_some hp
    rw [Bool.or_comm]; exact chainFlag2_or_dir hG hb hag hbeq
  | _ => cases hp

private theorem simpProvBoolOr_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    {fv : FVal Val .bool} (hp : simpProvBoolOr? a₁ b₁ = some fv) :
    FValGood ρ b fv (a₂.val || b₂.val) := by
  dsimp only [simpProvBoolOr?] at hp
  have hbg : BoolIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize b₁.fidiom = fb at hbg hp
  cases fb with
  | chainFlag2 c1Key cout coutKey =>
    dsimp only at hp
    cases haeq : (a₁.fkey == c1Key) with
    | true => rw [haeq, ite_eq_left rfl] at hp; cases hp; exact chainFlag2_or_dir hG ha hbg haeq
    | false =>
      rw [haeq, ite_eq_right Bool.false_ne_true] at hp
      exact simpProvBoolOr_none_rhs hG ha hb hp
  | _ => exact simpProvBoolOr_none_rhs hG ha hb hp

private theorem asSelectConst_good {ρ : FEnv} {b n : Nat} {idm : BitsIdiom Val n} {v : BitVec n}
    (h : BitsIdiomGood ρ b idm v) {cond : Arg Val .bool} {condk : FKey .bool}
    {k1 k2 : BitVec n} (hm : asSelectConst? idm = some (cond, condk, k1, k2)) :
    v = (if cond.val then k1 else k2) ∧ ArgKeyGood ρ b cond condk := by
  cases idm with
  | selectConst _ _ _ _ => cases hm; exact h
  | ofBoolVal _ _ _ =>
    cases hm; rcases h with ⟨_, hv, hck⟩
    exact ⟨hv.trans (by cases cond.val <;> rfl), hck⟩
  | _ => cases hm

private theorem simpProvSelectCmpOne_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) (o : CmpOp) {a₁ : Arg (FVal Val) (.bits n)} {a₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) {fv : FVal Val .bool}
    (hp : simpProvSelectCmpOne? o a₁ k3 = some fv) : FValGood ρ b fv (o.evalBits a₂.val k3) := by
  dsimp only [simpProvSelectCmpOne?] at hp
  cases hm : asSelectConst? a₁.fidiom with
  | none => rw [hm] at hp; cases hp
  | some p =>
    rcases p with ⟨cond, condk, k1, k2⟩; rw [hm] at hp; dsimp only at hp
    obtain ⟨hva, hck⟩ := asSelectConst_good (ha.fidiom_good hG) hm
    rw [hva, show o.evalBits (if cond.val then k1 else k2) k3 =
      if cond.val then o.evalBits k1 k3 else o.evalBits k2 k3 by cases cond.val <;> rfl]
    cases hbt : o.evalBits k1 k3 <;> cases hbf : o.evalBits k2 k3 <;> rw [hbt, hbf] at hp
    · cases hp; rw [show (if cond.val then false else false) = false by cases cond.val <;> rfl]
      exact ⟨rfl, rfl, trivial, ExtDefGood.none, trivial, IdiomDefGood.none⟩
    · cases hp
    · cases hp; rw [show (if cond.val then true else false) = cond.val by cases cond.val <;> rfl]
      exact ⟨rfl, hck.1, hck.2, ExtDefGood.none, trivial, IdiomDefGood.none⟩
    · cases hp; rw [show (if cond.val then true else true) = true by cases cond.val <;> rfl]
      exact ⟨rfl, rfl, trivial, ExtDefGood.none, trivial, IdiomDefGood.none⟩

private theorem simpProvSelectCmp_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {fv : FVal Val .bool} (hp : simpProvSelectCmp? o n a₁ b₁ = some fv) :
    FValGood ρ b fv (o.evalBits a₂.val b₂.val) := by
  dsimp only [simpProvSelectCmp?] at hp
  cases hbi : b₁.fout.imm? with
  | some k3 =>
    rw [hbi] at hp; rw [hb.fout_imm?_val hG hbi]; exact simpProvSelectCmpOne_sound hG o ha k3 hp
  | none =>
    rw [hbi] at hp; cases hai : a₁.fout.imm? with
    | some k3 =>
      rw [hai] at hp; rw [ha.fout_imm?_val hG hai, ← CmpOp.swap_evalBits]
      exact simpProvSelectCmpOne_sound hG o.swap hb k3 hp
    | none => rw [hai] at hp; cases hp

private theorem selectConstNegOne_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) (o : CmpOp) {a₁ : Arg (FVal Val) (.bits n)} {a₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (k3 : BitVec n) {cond : Arg Val .bool} {condk : FKey .bool}
    (hp : selectConstNegOne? o a₁ k3 = some (cond, condk)) :
    o.evalBits a₂.val k3 = !cond.val ∧ ArgKeyGood ρ b cond condk := by
  dsimp only [selectConstNegOne?] at hp
  cases hm : asSelectConst? a₁.fidiom with
  | none => rw [hm] at hp; cases hp
  | some p =>
    rcases p with ⟨c, ck, k1, k2⟩; rw [hm] at hp; dsimp only at hp
    obtain ⟨hft, heq⟩ := ite_some_eq_some hp; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    obtain ⟨hva, hck⟩ := asSelectConst_good (ha.fidiom_good hG) hm
    obtain ⟨ht, hf⟩ := Bool.and_eq_true_iff.mp hft
    have ht' : o.evalBits k1 k3 = false := by cases h : o.evalBits k1 k3 <;> simp [h] at ht ⊢
    refine ⟨?_, hck⟩; rw [hva]; cases c.val; exact hf; exact ht'

private theorem selectConstNeg_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {cond : Arg Val .bool} {condk : FKey .bool}
    (hp : selectConstNeg? o n a₁ b₁ = some (cond, condk)) :
    o.evalBits a₂.val b₂.val = !cond.val ∧ ArgKeyGood ρ b cond condk := by
  dsimp only [selectConstNeg?] at hp
  cases hbi : b₁.fout.imm? with
  | some k3 =>
    rw [hbi] at hp; rw [hb.fout_imm?_val hG hbi]; exact selectConstNegOne_sound hG o ha k3 hp
  | none =>
    rw [hbi] at hp; cases hai : a₁.fout.imm? with
    | some k3 =>
      rw [hai] at hp; rw [ha.fout_imm?_val hG hai, ← CmpOp.swap_evalBits]
      exact selectConstNegOne_sound hG o.swap hb k3 hp
    | none => rw [hai] at hp; cases hp

private theorem selectBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) {c₁ : Arg (FVal Val) .bool} {c₂ : Arg Val .bool}
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (hc : ArgRel G .bool c₁ c₂) (ha : ArgRel G (.bits n) a₁ a₂)
    (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (selectBitsIdiom n c₁ a₁ b₁) (if c₂.val then a₂.val else b₂.val) := by
  dsimp only [selectBitsIdiom]
  have hsc : BitsIdiomGood ρ b
      (match a₁.fout.imm?, b₁.fout.imm? with
        | some k1, some k2 => .selectConst c₁.fout c₁.fkey k1 k2
        | _, _ => .none) (if c₂.val then a₂.val else b₂.val) := by
    cases hai : a₁.fout.imm? with
    | none => trivial
    | some k1 =>
      cases hbi : b₁.fout.imm? with
      | none => trivial
      | some k2 =>
        exact ⟨by rw [hc.fout_val hG, ha.fout_imm?_val hG hai, hb.fout_imm?_val hG hbi],
          hc.argKeyGood hG⟩
  by_cases hpos : 0 < n
  · rw [dite_eq_left hpos]
    cases h10 : (a₁.fout.imm? == some 1#n && b₁.fout.imm? == some 0#n) with
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨ha1, hb0⟩ := Bool.and_eq_true_iff.mp h10
      refine ⟨hpos, ?_, hc.argKeyGood hG⟩
      rw [hc.fout_val hG, ha.fout_imm?_val hG (eq_of_beq ha1),
        hb.fout_imm?_val hG (eq_of_beq hb0)]
      cases c₂.val <;> rfl
    | false => rw [ite_eq_right Bool.false_ne_true]; exact hsc
  · rw [dite_eq_right hpos]; exact hsc

theorem OpRel.simpProv?_sound {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) {res : Tup (FVal Val) ts}
    (hprov : ({ code := code, args := args₁ } : Op (FVal Val) ts).simpProv? = some res)
    {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    ∃ xs, P xs ∧ FGood ρ b (Tup.zip res xs ++ G) := by
  refine opCode_simpProv_cases code
    (P := fun {sig ts} c => ∀ {args₁ args₂} (_ : TRel (ArgRel G) args₁ args₂)
      {res} (_ : ({ code := c, args := args₁ } : Op (FVal Val) ts).simpProv? = some res)
      {P} (_ : c.wp (vals args₂) P), ∃ xs, P xs ∧ FGood ρ b (Tup.zip res xs ++ G))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hargs hprov hw
  · intro t ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs res hprov P hw
    have ha := trel1 hargs; dsimp only [Op.simpProv?] at hprov
    cases hf : a₁.finv with
    | none => rw [hf] at hprov; cases hprov
    | some iv =>
      rw [hf] at hprov; obtain ⟨hk, rfl⟩ := ite_some_eq_some hprov
      exact simpProv_inv_sound hG .not_ trivial ha hf hk
        (by dsimp only [invOpVal, vals] at hw ⊢; rw [OpCode.wp_not] at hw; exact hw)
  · intro t ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs res hprov P hw
    have ha := trel1 hargs
    dsimp only [Op.simpProv?] at hprov; obtain ⟨hok, hprov⟩ := ite_opt_eq_some hprov
    cases hf : a₁.finv with
    | none => rw [hf] at hprov; cases hprov
    | some iv =>
      rw [hf] at hprov; obtain ⟨hk, rfl⟩ := ite_some_eq_some hprov
      exact simpProv_inv_sound hG .bswap hok ha hf hk
        (by dsimp only [invOpVal, vals] at hw ⊢; simp only [OpCode.wp_bswap] at hw; exact hw)
  · intro t ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs res hprov P hw
    have ha := trel1 hargs; dsimp only [Op.simpProv?] at hprov
    cases hf : a₁.finv with
    | none => rw [hf] at hprov; cases hprov
    | some iv =>
      rw [hf] at hprov; obtain ⟨hk, rfl⟩ := ite_some_eq_some hprov
      exact simpProv_inv_sound hG .rbit trivial ha hf hk
        (by dsimp only [invOpVal, vals] at hw ⊢; rw [OpCode.wp_rbit] at hw; exact hw)
  · intro m n ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs res hprov P hw
    have ha := trel1 hargs; dsimp only [Op.simpProv?] at hprov
    cases hf : a₁.fext with
    | none => rw [hf] at hprov; cases hprov
    | some e =>
      have hgood := ha.fext_good hG; rw [hf] at hgood
      have hgood' : BitsExtGood ρ b e a₂.val := hgood
      have hev := BitsExtGood.eval_eq hgood'
      rcases e with ⟨ek, em, hpos, hlt, esrc, eskey⟩
      rw [hf] at hprov; dsimp only at hprov
      obtain ⟨hm, rfl⟩ := dite_some_eq_some hprov; subst hm
      obtain ⟨_, hsk, hflt⟩ := hgood'
      have hv' : a₂.val.setWidth em = esrc.val := by
        rw [hev, ek.setWidth_eval_mid (Nat.le_refl _) (Nat.le_of_lt hlt)]
        cases ek <;> simp [ExtKind.eval_sext, ExtKind.eval_zext, BitVec.setWidth_eq]
      dsimp only [vals] at hw; rw [OpCode.wp_trunc] at hw
      exact ⟨(a₂.val.setWidth em, ()), hw,
        hG.cons ⟨hv'.symm, hv' ▸ hsk, hflt, ExtDefGood.none, trivial, IdiomDefGood.none⟩⟩
  · intro o n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs res hprov P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.simpProv?] at hprov
    dsimp only [vals] at hw; rw [OpCode.wp_cmp] at hw; dsimp only [liftCmp, cast_eq] at hw
    cases hc : simpProvCarryCmp? o n a₁ b₁ with
    | some fv =>
      rw [hc] at hprov; cases hprov
      exact ⟨(o.evalBits a₂.val b₂.val, ()), hw,
        hG.cons (simpProvCarryCmp_sound hG o n ha hb hc)⟩
    | none =>
      rw [hc] at hprov; rcases Option.map_eq_some_iff.mp hprov with ⟨fv, hfv, rfl⟩
      exact ⟨(o.evalBits a₂.val b₂.val, ()), hw,
        hG.cons (simpProvSelectCmp_sound hG o n ha hb hfv)⟩
  · intro ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs res hprov P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.simpProv?] at hprov
    rcases Option.map_eq_some_iff.mp hprov with ⟨fv, hfv, rfl⟩
    dsimp only [vals] at hw; rw [OpCode.wp_or] at hw; dsimp only [lift2] at hw
    exact ⟨(a₂.val || b₂.val, ()), hw, hG.cons (simpProvBoolOr_sound hG ha hb hfv)⟩
  · intro _ _ c hnone _ _ _ _ hprov _ _; rw [hnone] at hprov; cases hprov

/-! ## `Op.foldWrap` idiom-provenance soundness helpers -/

private theorem zextIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) : BitsIdiomGood ρ b (zextIdiom m n a₁) (a₂.val.setWidth n) := by
  by_cases hmn : m = 32 ∧ n = 64
  · obtain ⟨rfl, rfl⟩ := hmn; delta zextIdiom zextIdiom.match_4; dsimp only
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    generalize a₁.fidiom = fa at hai ⊢
    cases fa with
    | trunc64 _ _ =>
      rcases hai with ⟨hva, hsrc⟩; exact ⟨by rw [hva, setWidth_32_64_eq_mask32], hsrc⟩
    | _ => exact True.intro
  · rw [show zextIdiom m n a₁ = .none by
      delta zextIdiom zextIdiom.match_4; by_cases hm : m = 32
      · subst hm; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact dite_eq_right_of_eq_false (eq_false fun hn => hmn ⟨rfl, hn⟩)
      · exact dite_eq_right_of_eq_false (eq_false hm)]; trivial

private theorem truncIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) :
    BitsIdiomGood ρ b (truncIdiom m n a₁) (a₂.val.setWidth n) := by
  by_cases hmn : m = 64 ∧ n = 32
  · obtain ⟨rfl, rfl⟩ := hmn; exact ⟨by rw [ha.fout_val hG], ha.argKeyGood hG⟩
  · rw [show truncIdiom m n a₁ = .none by
      delta truncIdiom truncIdiom.match_1; by_cases hm : m = 64
      · subst hm; rw [dite_eq_left_of_eq_true (eq_true rfl)]
        exact dite_eq_right_of_eq_false (eq_false fun hn => hmn ⟨rfl, hn⟩)
      · exact dite_eq_right_of_eq_false (eq_false hm)]; trivial

private theorem and64MaskIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {x₁ : Arg (FVal Val) i64} {x₂ : Arg Val i64} (hx : ArgRel G i64 x₁ x₂) :
    BitsIdiomGood ρ b (and64MaskIdiom x₁) (x₂.val &&& mask32_64) := by
  have hhalf : BitsIdiomGood ρ b (.half32 false x₁.fout x₁.fkey) (x₂.val &&& mask32_64) :=
    ⟨by dsimp only [half32Val]; rw [hx.fout_val hG], hx.argKeyGood hG⟩
  dsimp only [and64MaskIdiom]; have hxi : BitsIdiomGood ρ b x₁.fidiom x₂.val := hx.fidiom_good hG
  generalize x₁.fidiom = fx at hxi ⊢
  cases fx with
  | mulSame32 isHi _ _ _ _ =>
    cases isHi
    · rcases hxi with ⟨hv, hu, hw⟩; exact ⟨by rw [hv], hu, hw⟩
    · exact hhalf
  | mulLoHi32 _ _ uk wk =>
    rcases hxi with ⟨hv, hu, hw⟩; dsimp only; cases fkey64Le uk wk
    · rw [ite_eq_right Bool.false_ne_true]
      exact ⟨by dsimp only [midPartVal, crossLoVal]; simp [hv], hw, hu⟩
    · rw [ite_eq_left rfl]; exact ⟨by dsimp only [midPartVal, crossLoVal]; simp [hv], hu, hw⟩
  | _ => exact hhalf

private theorem and64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (and64Idiom a₁ b₁) (a₂.val &&& b₂.val) := by
  dsimp only [and64Idiom]
  cases hbm : (b₁.fout.imm? == some 0xFFFFFFFF#64) with
  | true =>
    rw [ite_eq_left rfl, hb.fout_imm?_val hG (eq_of_beq hbm)]; exact and64MaskIdiom_good hG ha
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases ham : (a₁.fout.imm? == some 0xFFFFFFFF#64) with
    | true =>
      rw [ite_eq_left rfl, ha.fout_imm?_val hG (eq_of_beq ham), BitVec.and_comm]
      exact and64MaskIdiom_good hG hb
    | false => rw [ite_eq_right Bool.false_ne_true]; trivial

private theorem lshr64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (lshr64Idiom a₁ b₁) (a₂.val >>> (b₂.val.toNat % 64)) := by
  dsimp only [lshr64Idiom]
  cases hb32 : (b₁.fout.imm? == some 32#64) with
  | false => rw [ite_eq_right Bool.false_ne_true]; trivial
  | true =>
    rw [ite_eq_left rfl,
      show b₂.val.toNat % 64 = 32 by rw [hb.fout_imm?_val hG (eq_of_beq hb32)]; rfl]
    have hhalf : BitsIdiomGood ρ b (.half32 true a₁.fout a₁.fkey) (a₂.val >>> 32) :=
      ⟨by dsimp only [half32Val]; rw [ha.fout_val hG], ha.argKeyGood hG⟩
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    generalize a₁.fidiom = fa at hai ⊢
    cases fa with
    | mulSame32 isHi _ _ _ _ =>
      cases isHi
      · rcases hai with ⟨hv, hu, hw⟩
        exact ⟨by dsimp only [midPartVal, p00HiVal]; simp [hv], hu, hw⟩
      · exact hhalf
    | mulLoHi32 _ _ uk wk =>
      rcases hai with ⟨hv, hu, hw⟩; dsimp only; cases fkey64Le uk wk
      · rw [ite_eq_right Bool.false_ne_true]
        exact ⟨by dsimp only [hiPartVal, crossHiVal]; simp [hv], hw, hu⟩
      · rw [ite_eq_left rfl]; exact ⟨by dsimp only [hiPartVal, crossHiVal]; simp [hv], hu, hw⟩
    | midPart m0 m1 m2 _ _ _ _ =>
      cases m0 <;> cases m1 <;> cases m2 <;> try exact hhalf
      rcases hai with ⟨hv, hu, hw⟩; exact ⟨by dsimp only [hiPartVal, mid32Val]; simp [hv], hu, hw⟩
    | _ => exact hhalf

private theorem shl32CoreIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ : Arg (FVal Val) i64} {a₂ : Arg Val i64} (ha : ArgRel G i64 a₁ a₂) :
    BitsIdiomGood ρ b (shl32CoreIdiom a₁) (a₂.val <<< 32) := by
  dsimp only [shl32CoreIdiom]; have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize a₁.fidiom = fa at hai ⊢
  cases fa with
  | midPart m0 m1 m2 _ _ _ _ =>
    cases m0 <;> cases m1 <;> cases m2 <;> try exact True.intro
    · rcases hai with ⟨hv, hu, hw⟩; exact ⟨by rw [hv, midPart_false_true_true_shl32], hu, hw⟩
    · rcases hai with ⟨hv, hu, hw⟩; exact ⟨by dsimp only [mid32Val]; rw [hv], hu, hw⟩
  | crossSum32 _ _ _ _ => rcases hai with ⟨hv, hu, hw⟩; exact ⟨by rw [hv], hu, hw⟩
  | _ => exact True.intro

private theorem shl64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (shl64Idiom a₁ b₁) (a₂.val <<< (b₂.val.toNat % 64)) := by
  dsimp only [shl64Idiom]
  cases hb32 : (b₁.fout.imm? == some 32#64) with
  | false => rw [ite_eq_right Bool.false_ne_true]; trivial
  | true =>
    rw [ite_eq_left rfl,
      show b₂.val.toNat % 64 = 32 by rw [hb.fout_imm?_val hG (eq_of_beq hb32)]; rfl]
    exact shl32CoreIdiom_good hG ha

private theorem mul64Idiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂) :
    BitsIdiomGood ρ b (mul64Idiom a₁ b₁) (a₂.val * b₂.val) := by
  dsimp only [mul64Idiom]
  cases hb32 : (b₁.fout.imm? == some 0x100000000#64) with
  | true =>
    rw [ite_eq_left rfl, hb.fout_imm?_val hG (eq_of_beq hb32), mul_twoPow32_eq_shl32]
    exact shl32CoreIdiom_good hG ha
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    cases ha32 : (a₁.fout.imm? == some 0x100000000#64) with
    | true =>
      rw [ite_eq_left rfl, ha.fout_imm?_val hG (eq_of_beq ha32), BitVec.mul_comm,
        mul_twoPow32_eq_shl32]; exact shl32CoreIdiom_good hG hb
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
      have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
      generalize a₁.fidiom = fa at hai ⊢; generalize b₁.fidiom = fb at hbi ⊢
      cases fa with
      | half32 hiA u uk =>
        rcases hai with ⟨hva, hu⟩; cases fb with
        | half32 hiB w wk =>
          rcases hbi with ⟨hvb, hw⟩
          cases hiA <;> cases hiB <;> dsimp only [canonPair64]
          · cases fkey64Le uk wk
            · rw [ite_eq_right Bool.false_ne_true]
              exact ⟨by rw [hva, hvb, BitVec.mul_comm], hw, hu⟩
            · rw [ite_eq_left rfl]; exact ⟨by rw [hva, hvb], hu, hw⟩
          · exact ⟨by rw [hva, hvb], hu, hw⟩
          · exact ⟨by rw [hva, hvb, BitVec.mul_comm], hw, hu⟩
          · cases fkey64Le uk wk
            · rw [ite_eq_right Bool.false_ne_true]
              exact ⟨by rw [hva, hvb, BitVec.mul_comm], hw, hu⟩
            · rw [ite_eq_left rfl]; exact ⟨by rw [hva, hvb], hu, hw⟩
        | _ => cases hiA <;> exact True.intro
      | _ => exact True.intro

private theorem disjoint_ite_add {x y : Bool} (h : (!(x && y)) = true) (A : BitVec 64) :
    (if x then A else 0#64) + (if y then A else 0#64) = (if (x || y) then A else 0#64) := by
  cases x <;> cases y
  · exact BitVec.add_zero _
  · exact BitVec.zero_add _
  · exact BitVec.add_zero _
  · cases h

private theorem combineCrossBits_sum_eq {sameOps m1 m2 n1 n2 r1 r2 : Bool}
    (hc : combineCrossBits? sameOps m1 m2 n1 n2 = some (r1, r2))
    (X Y : BitVec 64) (hsame : sameOps = true → X = Y) :
    ((if m1 then X else 0#64) + (if m2 then Y else 0#64)) +
      ((if n1 then X else 0#64) + (if n2 then Y else 0#64)) =
    (if r1 then X else 0#64) + (if r2 then Y else 0#64) := by
  dsimp only [combineCrossBits?] at hc
  cases hdisj : (!(m1 && n1) && !(m2 && n2)) with
  | true =>
    rw [hdisj, ite_eq_left rfl] at hc; cases hc; obtain ⟨hd1, hd2⟩ := Bool.and_eq_true_iff.mp hdisj
    rw [← disjoint_ite_add hd1, ← disjoint_ite_add hd2]; ac_rfl
  | false =>
    rw [hdisj, ite_eq_right Bool.false_ne_true] at hc
    obtain ⟨hsq, heq⟩ := ite_some_eq_some hc; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsq
    rcases hsq with ⟨⟨⟨⟨hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [↓reduceIte, Bool.false_eq_true, BitVec.add_zero, hsame hs]

private theorem bits64_sum3 {m0 m1 m2 n0 n1 n2 r1 r2 : Bool} (A X Y : BitVec 64)
    (hd0 : (!(m0 && n0)) = true)
    (hc : ((if m1 then X else 0#64) + (if m2 then Y else 0#64)) +
      ((if n1 then X else 0#64) + (if n2 then Y else 0#64)) =
      (if r1 then X else 0#64) + (if r2 then Y else 0#64)) :
    ((if m0 then A else 0#64) + (if m1 then X else 0#64) + (if m2 then Y else 0#64)) +
    ((if n0 then A else 0#64) + (if n1 then X else 0#64) + (if n2 then Y else 0#64)) =
    (if (m0 || n0) then A else 0#64) + (if r1 then X else 0#64) + (if r2 then Y else 0#64) := by
  have hs0 := disjoint_ite_add hd0 A
  rw [← hs0, BitVec.add_assoc ((if m0 then A else 0#64) + (if n0 then A else 0#64)), ← hc]; ac_rfl

private theorem bits64_sum4 {h0 h1 h2 h3 k0 k1 k2 k3 r1 r2 : Bool} (A X Y B : BitVec 64)
    (hd0 : (!(h0 && k0)) = true) (hd3 : (!(h3 && k3)) = true)
    (hc : ((if h1 then X else 0#64) + (if h2 then Y else 0#64)) +
      ((if k1 then X else 0#64) + (if k2 then Y else 0#64)) =
      (if r1 then X else 0#64) + (if r2 then Y else 0#64)) :
    ((if h0 then A else 0#64) + (if h1 then X else 0#64) + (if h2 then Y else 0#64) +
      (if h3 then B else 0#64)) +
    ((if k0 then A else 0#64) + (if k1 then X else 0#64) + (if k2 then Y else 0#64) +
      (if k3 then B else 0#64)) =
    (if (h0 || k0) then A else 0#64) + (if r1 then X else 0#64) + (if r2 then Y else 0#64) +
      (if (h3 || k3) then B else 0#64) := by
  rw [← bits64_sum3 A X Y hd0 hc, ← disjoint_ite_add hd3 B]; ac_rfl

private theorem asHiPart_good {ρ : FEnv} {b : Nat} {idm : BitsIdiom Val 64} {v : BitVec 64}
    (h : BitsIdiomGood ρ b idm v)
    {h0 h1 h2 h3 : Bool} {u w : Arg Val i64} {uk wk : FKey i64}
    (has : asHiPart? idm = some (h0, h1, h2, h3, u, w, uk, wk)) :
    v = hiPartVal h0 h1 h2 h3 u.val w.val ∧ ArgKeyGood ρ b u uk ∧ ArgKeyGood ρ b w wk := by
  dsimp only [asHiPart?] at has
  cases idm with
  | mulSame32 isHi _ _ _ _ =>
    cases isHi <;> cases has
    rcases h with ⟨hv, hx, hy⟩
    exact ⟨by dsimp only [hiPartVal]; simp [hv], hx, hy⟩
  | hiPart _ _ _ _ _ _ _ _ => cases has; exact h
  | _ => cases has

private theorem add64MulIdiom_notBothHi_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    (hnot : asHiPart? a₁.fidiom = none ∨ asHiPart? b₁.fidiom = none)
    {idm : BitsIdiom Val 64} (hm : add64MulIdiom? a₁ b₁ = some idm) :
    BitsIdiomGood ρ b idm (a₂.val + b₂.val) := by
  dsimp only [add64MulIdiom?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm hnot; generalize b₁.fidiom = fb at hbi hm hnot
  cases fa with
  | mulLoHi32 u w uk wk =>
    cases fb with
    | mulLoHi32 w' u' wk' uk' =>
      dsimp only [asHiPart?] at hm; obtain ⟨hcond, heq⟩ := ite_some_eq_some hm
      obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
      rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hw', hu'⟩
      obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
      dsimp only [canonPair64] at heq
      cases hle : fkey64Le uk wk
      · rw [hle, ite_eq_right Bool.false_ne_true] at heq; cases heq
        exact ⟨by rw [hva, hvb, hueq, hweq, BitVec.add_comm], hw, hu⟩
      · rw [hle, ite_eq_left rfl] at heq; cases heq
        exact ⟨by rw [hva, hvb, hueq, hweq], hu, hw⟩
    | _ => dsimp only [asHiPart?] at hm; cases hm
  | midPart m0 m1 m2 u w uk wk =>
    cases fb with
    | midPart n0 n1 n2 u' w' uk' wk' =>
      dsimp only [asHiPart?] at hm; obtain ⟨hcond, hm⟩ := ite_opt_eq_some hm
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨huk, hwk⟩, hd0⟩
      rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
      obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
      cases hcb : combineCrossBits? (uk == wk) m1 m2 n1 n2 with
      | none => rw [hcb] at hm; cases hm
      | some rr =>
        rcases rr with ⟨r1, r2⟩; rw [hcb] at hm; cases hm
        refine ⟨?_, hu, hw⟩
        rw [hva, hvb, hueq, hweq]; dsimp only [midPartVal]
        exact bits64_sum3 (p00HiVal u.val w.val) (crossLoVal u.val w.val) (crossLoVal w.val u.val)
          hd0 (combineCrossBits_sum_eq hcb _ _ (fun hs => by rw [hu.eq_of_beq hw hs]))
    | _ => dsimp only [asHiPart?] at hm; cases hm
  | mulSame32 isH _ _ _ _ =>
    cases isH
    · dsimp only [asHiPart?] at hm; cases hm
    · rcases hnot with h | h; · cases h
      · rw [h] at hm; cases hm
  | hiPart _ _ _ _ _ _ _ _ =>
    rcases hnot with h | h; · cases h
    · rw [h] at hm; cases hm
  | _ => dsimp only [asHiPart?] at hm; cases hm

private theorem add64MulIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {idm : BitsIdiom Val 64} (hm : add64MulIdiom? a₁ b₁ = some idm) :
    BitsIdiomGood ρ b idm (a₂.val + b₂.val) := by
  cases hpa : asHiPart? a₁.fidiom with
  | none => exact add64MulIdiom_notBothHi_good hG ha hb (Or.inl hpa) hm
  | some pa =>
    cases hpb : asHiPart? b₁.fidiom with
    | none => exact add64MulIdiom_notBothHi_good hG ha hb (Or.inr hpb) hm
    | some pb =>
      rcases pa with ⟨h0, h1, h2, h3, u, w, uk, wk⟩
      rcases pb with ⟨k0, k1, k2, k3, u', w', uk', wk'⟩
      dsimp only [add64MulIdiom?] at hm; rw [hpa, hpb] at hm; dsimp only at hm
      obtain ⟨hva, hu, hw⟩ := asHiPart_good (ha.fidiom_good hG) hpa
      obtain ⟨hvb, hu', hw'⟩ := asHiPart_good (hb.fidiom_good hG) hpb
      obtain ⟨hcond, hm⟩ := ite_opt_eq_some hm
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨⟨huk, hwk⟩, hd0⟩, hd3⟩
      obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
      cases hcb : combineCrossBits? (uk == wk) h1 h2 k1 k2 with
      | none => rw [hcb] at hm; cases hm
      | some rr =>
        rcases rr with ⟨r1, r2⟩; rw [hcb] at hm; cases hm
        refine ⟨?_, hu, hw⟩
        rw [hva, hvb, hueq, hweq]; dsimp only [hiPartVal]
        exact bits64_sum4 (half32Val true u.val * half32Val true w.val)
          (crossHiVal u.val w.val) (crossHiVal w.val u.val) (mid32Val u.val w.val >>> 32)
          hd0 hd3 (combineCrossBits_sum_eq hcb _ _ (fun hs => by rw [hu.eq_of_beq hw hs]))

private theorem addCarryBaseIdiom_none_rhs {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (addCarryBaseIdiom n a₁ (.var ⟨b₁.fout, b₁.fkey, .none, none,
      (.none : BitsIdiom Val n)⟩)) (a₂.val + b₂.val) := by
  let b0 : Arg (FVal Val) (.bits n) := .var ⟨b₁.fout, b₁.fkey, .none, none, .none⟩
  change BitsIdiomGood ρ b (addCarryBaseIdiom n a₁ b0) _
  dsimp only [addCarryBaseIdiom]
  rw [show b0.fidiom = .none from rfl, show b0.fout = b₁.fout from rfl,
    show b0.fkey = b₁.fkey from rfl]
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize a₁.fidiom = fa at hai ⊢
  cases fa with
  | ofBoolVal hpos cin cink =>
    rcases hai with ⟨_, hva, hcin⟩
    exact ⟨hpos, by rw [hva, hb.fout_val hG, BitVec.add_comm], hb.argKeyGood hG, hcin⟩
  | _ => exact ⟨by rw [ha.fout_val hG, hb.fout_val hG], ha.argKeyGood hG, hb.argKeyGood hG⟩

private theorem addCarryBaseIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (addCarryBaseIdiom n a₁ b₁) (a₂.val + b₂.val) := by
  dsimp only [addCarryBaseIdiom]
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize b₁.fidiom = fb at hbi ⊢
  cases fb with
  | ofBoolVal hpos cin cink =>
    rcases hbi with ⟨_, hvb, hcin⟩
    exact ⟨hpos, by rw [ha.fout_val hG, hvb], ha.argKeyGood hG, hcin⟩
  | _ => exact addCarryBaseIdiom_none_rhs hG ha hb

private theorem andBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (andBitsIdiom n a₁ b₁) (a₂.val &&& b₂.val) := by
  by_cases hn : n = 64
  · subst hn; exact and64Idiom_good hG ha hb
  · rw [show andBitsIdiom n a₁ b₁ = .none by
      delta andBitsIdiom andBitsIdiom.match_1; exact dite_eq_right_of_eq_false (eq_false hn)]
    trivial

private theorem lshrBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (lshrBitsIdiom n a₁ b₁) (a₂.val >>> (b₂.val.toNat % n)) := by
  by_cases hn : n = 64
  · subst hn; exact lshr64Idiom_good hG ha hb
  · rw [show lshrBitsIdiom n a₁ b₁ = .none by
      delta lshrBitsIdiom andBitsIdiom.match_1; exact dite_eq_right_of_eq_false (eq_false hn)]
    trivial

private theorem shlBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (shlBitsIdiom n a₁ b₁) (a₂.val <<< (b₂.val.toNat % n)) := by
  by_cases hn : n = 64
  · subst hn; exact shl64Idiom_good hG ha hb
  · rw [show shlBitsIdiom n a₁ b₁ = .none by
      delta shlBitsIdiom andBitsIdiom.match_1; exact dite_eq_right_of_eq_false (eq_false hn)]
    trivial

private theorem mulBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (mulBitsIdiom n a₁ b₁) (a₂.val * b₂.val) := by
  by_cases hn : n = 64
  · subst hn; exact mul64Idiom_good hG ha hb
  · rw [show mulBitsIdiom n a₁ b₁ = .none by
      delta mulBitsIdiom andBitsIdiom.match_1; exact dite_eq_right_of_eq_false (eq_false hn)]
    trivial

private theorem addBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (addBitsIdiom n a₁ b₁) (a₂.val + b₂.val) := by
  by_cases hn : n = 64
  · subst hn; delta addBitsIdiom andBitsIdiom.match_1; dsimp only
    cases hm : add64MulIdiom? a₁ b₁ with
    | some _ => exact add64MulIdiom_good hG ha hb hm
    | none => exact addCarryBaseIdiom_good hG ha hb
  · have h0 : addBitsIdiom n a₁ b₁ = addCarryBaseIdiom n a₁ b₁ := by
      delta addBitsIdiom andBitsIdiom.match_1; exact dite_eq_right_of_eq_false (eq_false hn)
    rw [h0]; exact addCarryBaseIdiom_good hG ha hb

private theorem subBitsIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {n : Nat} {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BitsIdiomGood ρ b (subBitsIdiom n a₁ b₁) (a₂.val - b₂.val) := by
  dsimp only [subBitsIdiom]
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize b₁.fidiom = fb at hbi ⊢
  cases fb with
  | ofBoolVal hpos bin bink =>
    rcases hbi with ⟨_, hvb, hbin⟩
    exact ⟨hpos, by rw [ha.fout_val hG, hvb], ha.argKeyGood hG, hbin⟩
  | _ => exact ⟨by rw [ha.fout_val hG, hb.fout_val hG], ha.argKeyGood hG, hb.argKeyGood hG⟩

private theorem cmpBitsBoolIdiom_ugt_none_rhs {n : Nat}
    (a b : Arg (FVal Val) (.bits n)) :
    cmpBitsBoolIdiom .ugt n a (.var ⟨b.fout, b.fkey, .none, none, .none⟩) =
      cmpBitsBoolIdiom .ult n (.var ⟨b.fout, b.fkey, .none, none, .none⟩) a := by
  dsimp only [cmpBitsBoolIdiom, asSubPair?]; cases a.fidiom <;> rfl

private theorem cmpBitsBoolIdiom_ugt_eq_ult {n : Nat} (a b : Arg (FVal Val) (.bits n)) :
    cmpBitsBoolIdiom .ugt n a b = cmpBitsBoolIdiom .ult n b a := by
  dsimp only [cmpBitsBoolIdiom]
  generalize b.fidiom = fb
  cases fb with
  | addcChain _ _ _ _ => rfl
  | subPlain _ _ _ _ => dsimp only [asSubPair?]; cases a.fidiom <;> rfl
  | subbDiff _ _ _ _ _ _ => dsimp only [asSubPair?]; cases a.fidiom <;> rfl
  | _ => exact cmpBitsBoolIdiom_ugt_none_rhs a b

private theorem cmpBitsBoolIdiom_ult_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BoolIdiomGood ρ b (cmpBitsBoolIdiom .ult n a₁ b₁) (a₂.val.ult b₂.val) := by
  have hult_dec : a₂.val.ult b₂.val = decide (a₂.val.toNat < b₂.val.toNat) := by
    rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, decide_eq_true_eq]
  have hbor1 : BoolIdiomGood ρ b (.borrow1 n a₁.fout b₁.fout a₁.fkey b₁.fkey)
      (a₂.val.ult b₂.val) :=
    ⟨by rw [hult_dec, ha.fout_val hG, hb.fout_val hG], ha.argKeyGood hG, hb.argKeyGood hG⟩
  have hsubPair : ∀ {x y : Arg Val (.bits n)} {xk yk : FKey (.bits n)},
      a₂.val = x.val - y.val → ArgKeyGood ρ b x xk → ArgKeyGood ρ b y yk →
      BoolIdiomGood ρ b
        (cmpBitsBoolIdiom .ult n (.var ⟨a₁.fout, a₁.fkey, .none, none,
          (.subPlain x y xk yk : BitsIdiom Val n)⟩) b₁)
        (a₂.val.ult b₂.val) := by
    intro x y xk yk hva hx hy
    dsimp only [cmpBitsBoolIdiom]
    have h1 : (Arg.var ⟨a₁.fout, a₁.fkey, .none, none,
      (.subPlain x y xk yk : BitsIdiom Val n)⟩).fidiom = .subPlain x y xk yk := rfl
    have h2 : (Arg.var ⟨a₁.fout, a₁.fkey, .none, none,
      (.subPlain x y xk yk : BitsIdiom Val n)⟩).fout = a₁.fout := rfl
    have h3 : (Arg.var ⟨a₁.fout, a₁.fkey, .none, none,
      (.subPlain x y xk yk : BitsIdiom Val n)⟩).fkey = a₁.fkey := rfl
    rw [h1, h2, h3]; dsimp only [asSubPair?]
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
    generalize b₁.fidiom = fb at hbi ⊢
    cases fb with
    | ofBoolVal hpos bin bink =>
      rcases hbi with ⟨_, hvb, hbin⟩
      exact ⟨by rw [hva, hvb, ult_sub_ofBool_eq hpos], hx, hy, hbin⟩
    | _ => exact hbor1
  dsimp only [cmpBitsBoolIdiom]
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize a₁.fidiom = fa at hai ⊢
  cases fa with
  | addcChain s1Key c1Key cout coutk =>
    dsimp only
    cases hbeq : (b₁.fkey == s1Key) with
    | false => rw [ite_eq_right Bool.false_ne_true]; exact hbor1
    | true =>
      rw [ite_eq_left rfl]
      rcases hai with ⟨s1, cin, hn, hva, hs1, _, hc1, hc1lt, hcout⟩
      have hbval : b₂.val = s1 :=
        (hb.fkey_ev hG).symm.trans ((congrArg (FKey.fev ρ) (eq_of_beq hbeq)).trans hs1)
      have hev : a₂.val.ult b₂.val = decide (2 ^ n ≤ s1.toNat + cin.toNat) := by
        rw [hva, hbval, ult_add_ofBool_eq hn]
      exact ⟨by rw [hev]; exact hc1, hc1lt, hcout⟩
  | subPlain _ _ _ _ => rcases hai with ⟨hva, hx, hy⟩; exact hsubPair hva hx hy
  | subbDiff _ _ _ _ _ _ => rcases hai with ⟨hva, _, hx, hy, _⟩; exact hsubPair hva hx hy
  | _ => exact hbor1

private theorem cmpBitsBoolIdiom_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (o : CmpOp) (n : Nat)
    {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) :
    BoolIdiomGood ρ b (cmpBitsBoolIdiom o n a₁ b₁) (o.evalBits a₂.val b₂.val) := by
  cases o with
  | ult => exact cmpBitsBoolIdiom_ult_good hG ha hb
  | ugt => rw [cmpBitsBoolIdiom_ugt_eq_ult]; exact cmpBitsBoolIdiom_ult_good hG hb ha
  | _ => exact True.intro

private theorem extTarget_good {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    (k : ExtKind) {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) {tg : BitsExt Val n} (htg : extTarget (n := n) k a₁ = some tg) :
    tg.kind = k ∧ tg.srcKey.fev ρ = tg.src.val ∧ tg.srcKey.FLt b ∧
    k.eval n tg.src.val = k.eval n a₂.val := by
  dsimp only [extTarget] at htg
  obtain ⟨hm, htg⟩ := dite_opt_eq_some htg
  have hself : ∀ (ht : (if hpos : 0 < m then
      some ⟨k, m, hpos, hm, a₁.fout, a₁.fkey⟩ else none) = some tg),
      tg.kind = k ∧ tg.srcKey.fev ρ = tg.src.val ∧ tg.srcKey.FLt b ∧
      k.eval n tg.src.val = k.eval n a₂.val := fun ht => by
    obtain ⟨_, rfl⟩ := dite_some_eq_some ht
    exact ⟨rfl, (ha.fkey_ev hG).trans (ha.fout_val hG).symm, ha.fkey_FLt hG,
      congrArg (k.eval n) (ha.fout_val hG)⟩
  cases hf : a₁.fext with
  | none => rw [hf] at htg; exact hself htg
  | some e =>
    have hgood := ha.fext_good hG; rw [hf] at hgood
    have hgood' : BitsExtGood ρ b e a₂.val := hgood
    have hev := BitsExtGood.eval_eq hgood'
    rw [hf] at htg; dsimp only at htg
    cases heq : (e.kind == k) with
    | true =>
      rw [heq, ite_eq_left rfl] at htg; cases htg
      have hk : e.kind = k := eq_of_beq heq
      obtain ⟨_, hsk, hflt⟩ := hgood'
      refine ⟨rfl, hsk, hflt, ?_⟩
      rw [hev, hk, k.eval_eval_le e.hpos (Nat.le_of_lt e.hlt) (Nat.le_of_lt hm)]
    | false => rw [heq, ite_eq_right Bool.false_ne_true] at htg; exact hself htg

private theorem foldRewrite_ext_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    (k : ExtKind) {m n : Nat} {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) {P : Tup Val [.bits n] → Prop} (hw : P (k.eval n a₂.val, ())) :
    let op₁ : Op (FVal Val) [.bits n] := ⟨k.toOpCode m n, (a₁, ())⟩
    op₁.foldRewrite.wp fun xs =>
      P xs ∧ FGood (fupdTup ρ b xs) (b + 1) (Tup.zip (op₁.foldWrap b xs) xs ++ G) := by
  cases k
  · cases htg : extTarget (n := n) .sext a₁ with
    | none =>
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      exact Op.wp_mono (fun xs hxs => ⟨hxs, hG.freshFVals xs⟩) (by
        dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_sext, ha.fout_val hG]; exact hw)
    | some tg =>
      obtain ⟨hk, hsk, hflt, hev⟩ := extTarget_good hG .sext ha htg
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      rcases tg with ⟨tk, tm, thpos, thlt, tsrc, tsk⟩; dsimp only at hk; subst hk
      dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_sext]; rw [ExtKind.eval_sext] at hev hw
      exact ⟨hev ▸ hw, hG.cons_ext .sext thpos thlt (idm := .none) hsk hflt trivial⟩
  · cases htg : extTarget (n := n) .zext a₁ with
    | none =>
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      exact Op.wp_mono (fun xs hxs => ⟨hxs, hG.freshFVals xs⟩) (by
        dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_zext, ha.fout_val hG]; exact hw)
    | some tg =>
      obtain ⟨hk, hsk, hflt, hev⟩ := extTarget_good hG .zext ha htg
      have hzid : BitsIdiomGood ρ b (zextIdiom m n a₁) (ExtKind.eval .zext n tg.src.val) := by
        rw [hev, ExtKind.eval_zext]; exact zextIdiom_good hG (n := n) ha
      dsimp only [ExtKind.toOpCode, Op.foldRewrite, Op.foldWrap]; rw [htg]
      rcases tg with ⟨tk, tm, thpos, thlt, tsrc, tsk⟩; dsimp only at hk; subst hk
      dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_zext]; rw [ExtKind.eval_zext] at hev hw
      exact ⟨hev ▸ hw, hG.cons_ext .zext thpos thlt hsk hflt hzid⟩

private theorem foldRewrite_inv_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {t : Ty} (k : InvKind) (hok : invOpOk k t) {a₁ : Arg (FVal Val) t} {a₂ : Arg Val t}
    (ha : ArgRel G t a₁ a₂) {P : Tup Val [t] → Prop} (hw : P (invOpVal k t a₂.val, ())) :
    P (invOpVal k t a₁.fout.val, ()) ∧
    FGood (fupdTup ρ b (ts := [t]) (invOpVal k t a₁.fout.val, ())) (b + 1)
      (⟨t, ⟨.var (invOpVal k t a₁.fout.val), .var b, .none, some ⟨k, a₁.fout, a₁.fkey⟩, .none⟩,
        invOpVal k t a₁.fout.val⟩ :: G) :=
  ⟨by rw [ha.fout_val hG]; exact hw,
    hG.cons_inv k hok rfl ((ha.fkey_ev hG).trans (ha.fout_val hG).symm) (ha.fkey_FLt hG)⟩

private theorem foldRewrite_hidm1 {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat} (hG : FGood ρ b G)
    {t : Ty} {P' : Tup Val [t] → Prop} (op' : Op Val [t]) (v : Val t) (idm : IdiomDef Val t)
    (hop : op'.wp (fun xs => xs = (v, ()))) (hPv : P' (v, ())) (hidm : IdiomDefGood ρ b idm v) :
    op'.wp fun xs =>
      P' xs ∧ FGood (fupdTup ρ b xs) (b + 1)
        (Tup.zip (⟨.var xs.1, .var b, .none, none, idm⟩, ()) xs ++ G) :=
  Op.wp_mono (fun xs hxs => by subst hxs; exact ⟨hPv, hG.cons_idiom hidm⟩) hop

private theorem foldRewrite_trunc_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b m n : Nat}
    (hG : FGood ρ b G) {a₁ : Arg (FVal Val) (.bits m)} {a₂ : Arg Val (.bits m)}
    (ha : ArgRel G (.bits m) a₁ a₂) {P : Tup Val [.bits n] → Prop}
    (hw : (OpCode.trunc m n).wp (vals (a₂, ())) P) :
    let op₁ : Op (FVal Val) [.bits n] := ⟨.trunc m n, (a₁, ())⟩
    op₁.foldRewrite.wp fun xs =>
      P xs ∧ FGood (fupdTup ρ b xs) (b + 1) (Tup.zip (op₁.foldWrap b xs) xs ++ G) := by
  dsimp only [Op.foldRewrite, Op.foldWrap]
  cases htg : truncTarget? m n a₁ with
  | none =>
    dsimp only [vals] at hw; rw [OpCode.wp_trunc] at hw
    exact foldRewrite_hidm1 hG (t := .bits n) _ (a₂.val.setWidth n) (truncIdiom m n a₁)
      (by dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_trunc, ha.fout_val hG])
      hw (truncIdiom_good hG ha)
  | some _ =>
    dsimp only [truncTarget?] at htg
    obtain ⟨hnm, htg⟩ := dite_opt_eq_some htg
    cases hf : a₁.fext with
    | none => rw [hf] at htg; cases htg
    | some e =>
      have hgood := ha.fext_good hG; rw [hf] at hgood
      have hgood' : BitsExtGood ρ b e a₂.val := hgood
      have hev := BitsExtGood.eval_eq hgood'
      obtain ⟨_, hsk, hflt⟩ := hgood'; rw [hf] at htg; dsimp only at htg
      by_cases hle : n ≤ e.m
      · rw [dite_eq_left hle] at htg; cases htg
        dsimp only [Op.wp, op1, vals] at hw ⊢; rw [OpCode.wp_trunc] at hw ⊢
        have hsw : e.src.val.setWidth n = a₂.val.setWidth n := by
          rw [hev]; exact (e.kind.setWidth_eval_narrow hle (Nat.le_of_lt e.hlt) e.src.val).symm
        exact ⟨hsw ▸ hw, hG.freshFVals _⟩
      · rw [dite_eq_right hle] at htg; cases htg
        have hlt : e.m < n := Nat.lt_of_not_ge hle
        have hsw : e.kind.eval n e.src.val = a₂.val.setWidth n := by
          rw [hev]
          exact (e.kind.setWidth_eval_mid (Nat.le_of_lt hlt) (Nat.le_of_lt hnm) e.src.val).symm
        rcases e with ⟨ek, em, hpos, hlt0, esrc, eskey⟩
        dsimp only [vals] at hw; rw [OpCode.wp_trunc] at hw
        cases ek
        · dsimp only [ExtKind.toOpCode, Op.wp, op1, vals]; rw [OpCode.wp_sext]
          rw [ExtKind.eval_sext] at hsw
          exact ⟨hsw ▸ hw, hG.cons_ext .sext hpos hlt (idm := .none) hsk hflt trivial⟩
        · dsimp only [ExtKind.toOpCode, Op.wp, op1, vals]; rw [OpCode.wp_zext]
          rw [ExtKind.eval_zext] at hsw
          exact ⟨hsw ▸ hw, hG.cons_ext .zext hpos hlt (idm := .none) hsk hflt trivial⟩

private theorem foldRewrite_binBits_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) (code : OpCode [.bits n, .bits n] [.bits n])
    {a₁ b₁ : Arg (FVal Val) (.bits n)} (v : BitVec n) (idm : BitsIdiom Val n)
    (hwp : code.wp (a₁.fout.val, b₁.fout.val, ()) (fun xs => xs = (v, ())))
    {P : Tup Val [.bits n] → Prop} (hPv : P (v, ()))
    (hidm : BitsIdiomGood ρ b idm v) :
    (⟨code, tupMapArg (fun _ => Arg.fout) (a₁, b₁, ())⟩ : Op Val [.bits n]).rewrite.wp fun xs =>
      P xs ∧ FGood (fupdTup ρ b xs) (b + 1)
        (Tup.zip (⟨.var xs.1, .var b, .none, none, idm⟩, ()) xs ++ G) :=
  foldRewrite_hidm1 hG (t := .bits n) _ v idm (Op.rewrite_wp _ _ hwp) hPv hidm

theorem OpRel.foldRewrite_wp {G : Ctx (FVal Val) Val} {ρ : (t : Ty) → Nat → Val t} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    let op₁ : Op (FVal Val) ts := ⟨code, args₁⟩
    op₁.foldRewrite.wp fun xs =>
      P xs ∧ FGood (fupdTup ρ b xs) (b + ts.length) (Tup.zip (op₁.foldWrap b xs) xs ++ G) := by
  have hdef : ∀ {ts' : List Ty} {P' : Tup Val ts' → Prop} (op' : Op Val ts'), op'.wp P' →
      op'.wp fun xs =>
        P' xs ∧ FGood (fupdTup ρ b xs) (b + ts'.length) (Tup.zip (freshFVals ts' xs b) xs ++ G) :=
    fun _ hwp => Op.wp_mono (fun xs hxs => ⟨hxs, hG.freshFVals xs⟩) hwp
  refine opCode_foldRewrite_cases code
    (P := fun {sig ts} c => ∀ {args₁ args₂} (_ : TRel (ArgRel G) args₁ args₂)
      {P} (_ : c.wp (vals args₂) P),
      let op₁ : Op (FVal Val) ts := ⟨c, args₁⟩
      op₁.foldRewrite.wp fun xs =>
        P xs ∧ FGood (fupdTup ρ b xs) (b + ts.length) (Tup.zip (op₁.foldWrap b xs) xs ++ G))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hargs hw
  · intro o n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.foldRewrite, Op.foldWrap]
    dsimp only [vals] at hw; rw [OpCode.wp_cmp] at hw; dsimp only [liftCmp, cast_eq] at hw
    cases hneg : selectConstNeg? o n a₁ b₁ with
    | some p =>
      rcases p with ⟨cond, condk⟩
      obtain ⟨heval, hck⟩ := selectConstNeg_sound hG o n ha hb hneg
      dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_not]; dsimp only [lift1]
      exact ⟨heval ▸ hw, hG.cons_inv .not_ trivial rfl hck.1 hck.2⟩
    | none =>
      obtain ⟨hev, _, _, _⟩ := narrowCmp_sound hG o ha hb
      refine foldRewrite_hidm1 hG (t := .bool) _ (o.evalBits a₂.val b₂.val)
        (cmpBitsBoolIdiom o n a₁ b₁) ?_ hw (cmpBitsBoolIdiom_good hG o n ha hb)
      cases himm : (narrowCmp o n a₁ b₁).rhs.imm? with
      | some c =>
        dsimp only [Op.wp, op2, vals]; rw [OpCode.wp_cmp]
        dsimp only [liftCmp, Arg.val_imm, cast_eq]
        rw [normBitsCmpImm_eval, ← imm?_eq_some_val himm, hev]
      | none =>
        dsimp only [Op.wp, op2, vals]; rw [OpCode.wp_cmp]; dsimp only [liftCmp, cast_eq]; rw [hev]
  · intro o t m h _ hrw hwr ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs
    dsimp only; rw [hrw, funext fun xs => hwr a₁ b₁ b xs]; refine hdef _ ?_
    cases hcond : (!t.hasFloat && a₁.fout.imm?.isSome && b₁.fout.imm?.isNone) with
    | true =>
      rw [ite_eq_left rfl]; subst h
      dsimp only [Op.wp, op2, vals] at hw ⊢; rw [OpCode.wp_cmp] at hw ⊢
      dsimp only [cast_eq] at hw ⊢; rw [ha.fout_val hG, hb.fout_val hG, liftCmp_swap]; exact hw
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      dsimp only [Op.wp, op2, vals] at hw ⊢; rw [ha.fout_val hG, hb.fout_val hG]; exact hw
  · intro ⟨c₁, a₁, b₁, ⟨⟩⟩ ⟨c₂, a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨hc, ha, hb⟩ := trel3' hargs; dsimp only [Op.foldRewrite, Op.foldWrap]
    dsimp only [vals] at hw; rw [OpCode.wp_select] at hw
    cases hft : (a₁.fout.imm? == some false && b₁.fout.imm? == some true) with
    | true =>
      simp only [↓reduceIte]; obtain ⟨ha0, hb1⟩ := Bool.and_eq_true_iff.mp hft
      rw [ha.fout_imm?_val hG (eq_of_beq ha0), hb.fout_imm?_val hG (eq_of_beq hb1)] at hw
      dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_not]
      have hnot : (if c₂.val then false else true) = invOpVal .not_ .bool c₂.val := by
        cases c₂.val <;> rfl
      exact foldRewrite_inv_wp hG .not_ trivial hc (hnot ▸ hw)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases htr : (a₁.fout.imm? == some true) with
      | true =>
        rw [ite_eq_left rfl]; refine hdef _ ?_
        dsimp only [Op.wp, op2, vals]; rw [OpCode.wp_or]; dsimp only [lift2]
        rw [hc.fout_val hG, hb.fout_val hG]; rw [ha.fout_imm?_val hG (eq_of_beq htr)] at hw
        cases hcv : c₂.val <;>
          simp only [hcv, Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true] at hw ⊢ <;>
          exact hw
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        cases hfl : (b₁.fout.imm? == some false) with
        | true =>
          rw [ite_eq_left rfl]; refine hdef _ ?_
          dsimp only [Op.wp, op2, vals]; rw [OpCode.wp_and]; dsimp only [lift2]
          rw [hc.fout_val hG, ha.fout_val hG]; rw [hb.fout_imm?_val hG (eq_of_beq hfl)] at hw
          cases hcv : c₂.val <;>
            simp only [hcv, Bool.true_and, Bool.false_and, ↓reduceIte,
              Bool.false_eq_true] at hw ⊢ <;> exact hw
        | false =>
          rw [ite_eq_right Bool.false_ne_true]; refine hdef _ ?_
          dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_select]
          rw [hc.fout_val hG, ha.fout_val hG, hb.fout_val hG]; exact hw
  · intro n ⟨c₁, a₁, b₁, ⟨⟩⟩ ⟨c₂, a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨hc, ha, hb⟩ := trel3' hargs; dsimp only [Op.foldRewrite, Op.foldWrap]
    dsimp only [vals] at hw; rw [OpCode.wp_select] at hw
    refine foldRewrite_hidm1 hG (t := .bits n) _ (if c₂.val then a₂.val else b₂.val)
      (selectBitsIdiom n c₁ a₁ b₁) ?_ hw (selectBitsIdiom_good hG hc ha hb)
    cases h10 : (decide (0 < n) && a₁.fout.imm? == some 1#n && b₁.fout.imm? == some 0#n) with
    | true =>
      rw [ite_eq_left rfl]
      obtain ⟨h10a, hb0⟩ := Bool.and_eq_true_iff.mp h10
      obtain ⟨_, ha1⟩ := Bool.and_eq_true_iff.mp h10a
      dsimp only [Op.wp, op1, vals]; rw [OpCode.wp_ofBool, hc.fout_val hG,
        ha.fout_imm?_val hG (eq_of_beq ha1), hb.fout_imm?_val hG (eq_of_beq hb0)]
      cases c₂.val <;> rfl
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_select, hc.fout_val hG,
        ha.fout_val hG, hb.fout_val hG]
  · intro n ⟨c₁, ⟨⟩⟩ ⟨c₂, ⟨⟩⟩ hargs P hw
    have hc := trel1 hargs; dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap]
    by_cases hpos : 0 < n
    · simp only [hpos, ↓reduceDIte]
      dsimp only [vals] at hw; rw [OpCode.wp_ofBool] at hw
      exact foldRewrite_hidm1 hG (t := .bits n) _ (BitVec.ofNat n c₂.val.toNat)
        (BitsIdiom.ofBoolVal hpos c₁.fout c₁.fkey)
        (by dsimp only [Op.wp, tupMapArg, vals]; rw [OpCode.wp_ofBool, hc.fout_val hG])
        hw ⟨hpos, by rw [hc.fout_val hG], hc.argKeyGood hG⟩
    · simp only [hpos, ↓reduceDIte]
      exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ (.cons hc .nil)).fout_wp hG hw))
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [vals] at hw; rw [OpCode.wp_and] at hw
    exact foldRewrite_binBits_wp hG (.and (.bits n)) (a₂.val &&& b₂.val) (andBitsIdiom n a₁ b₁)
      (by rw [OpCode.wp_and]; dsimp only [lift2]; rw [ha.fout_val hG, hb.fout_val hG])
      hw (andBitsIdiom_good hG ha hb)
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [vals] at hw; rw [OpCode.wp_lshr] at hw
    exact foldRewrite_binBits_wp hG (.lshr (.bits n)) (a₂.val >>> (b₂.val.toNat % n))
      (lshrBitsIdiom n a₁ b₁)
      (by rw [OpCode.wp_lshr]; dsimp only [lift2]; rw [ha.fout_val hG, hb.fout_val hG])
      hw (lshrBitsIdiom_good hG ha hb)
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [vals] at hw; rw [OpCode.wp_shl] at hw
    exact foldRewrite_binBits_wp hG (.shl (.bits n)) (a₂.val <<< (b₂.val.toNat % n))
      (shlBitsIdiom n a₁ b₁)
      (by rw [OpCode.wp_shl]; dsimp only [lift2]; rw [ha.fout_val hG, hb.fout_val hG])
      hw (shlBitsIdiom_good hG ha hb)
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [vals] at hw; rw [OpCode.wp_mul] at hw
    exact foldRewrite_binBits_wp hG (.mul (.bits n)) (a₂.val * b₂.val) (mulBitsIdiom n a₁ b₁)
      (by rw [OpCode.wp_mul]; dsimp only [lift2]; rw [ha.fout_val hG, hb.fout_val hG])
      hw (mulBitsIdiom_good hG ha hb)
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [vals] at hw; rw [OpCode.wp_add] at hw
    exact foldRewrite_binBits_wp hG (.add (.bits n)) (a₂.val + b₂.val) (addBitsIdiom n a₁ b₁)
      (by rw [OpCode.wp_add]; dsimp only [lift2]; rw [ha.fout_val hG, hb.fout_val hG])
      hw (addBitsIdiom_good hG ha hb)
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [vals] at hw; rw [OpCode.wp_sub] at hw
    exact foldRewrite_binBits_wp hG (.sub (.bits n)) (a₂.val - b₂.val) (subBitsIdiom n a₁ b₁)
      (by rw [OpCode.wp_sub]; dsimp only [lift2]; rw [ha.fout_val hG, hb.fout_val hG])
      hw (subBitsIdiom_good hG ha hb)
  · intro m n ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs P hw
    have ha := trel1 hargs; dsimp only [vals] at hw; rw [OpCode.wp_sext] at hw
    exact foldRewrite_ext_wp hG .sext ha (by rw [ExtKind.eval_sext]; exact hw)
  · intro m n ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs P hw
    have ha := trel1 hargs; dsimp only [vals] at hw; rw [OpCode.wp_zext] at hw
    exact foldRewrite_ext_wp hG .zext ha (by rw [ExtKind.eval_zext]; exact hw)
  · intro m n ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs P hw
    exact foldRewrite_trunc_wp hG (trel1 hargs) hw
  · intro t ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs P hw
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap, Op.wp, tupMapArg, vals]
    exact foldRewrite_inv_wp hG .not_ trivial (trel1 hargs)
      (by dsimp only [invOpVal, vals] at hw ⊢; rw [OpCode.wp_not] at hw; exact hw)
  · intro t ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs P hw
    have ha := trel1 hargs
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap, Op.wp, tupMapArg, vals]
    dsimp only [vals] at hw; simp only [OpCode.wp_bswap] at hw ⊢
    cases hok : t.bswapOk with
    | true =>
      simp only [↓reduceIte] at hw ⊢
      exact foldRewrite_inv_wp hG .bswap hok ha (by dsimp only [invOpVal] at hw ⊢; exact hw)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
      exact ⟨by rw [ha.fout_val hG]; exact hw, hG.freshFVals _⟩
  · intro t ⟨a₁, ⟨⟩⟩ ⟨a₂, ⟨⟩⟩ hargs P hw
    dsimp only [Op.foldRewrite, Op.rewrite, Op.foldWrap, Op.wp, tupMapArg, vals]
    exact foldRewrite_inv_wp hG .rbit trivial (trel1 hargs)
      (by dsimp only [invOpVal, vals] at hw ⊢; rw [OpCode.wp_rbit] at hw; exact hw)
  · intro _ _ c hrw hwr args₁ args₂ hargs P hw
    dsimp only; rw [hrw, funext fun xs => hwr args₁ b xs]
    exact hdef _ (Op.rewrite_wp _ _ ((OpRel.mk _ hargs).fout_wp hG hw))

/-! ## Soundness of 2-result idiom promotions (`Op.idiomEmit?` and `Op.foldEmitCore`) -/

theorem FGood.cons_two_first {ρ : FEnv} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) (t₀ t₁ : Ty) (v₀ : Val t₀) (v₁ : Val t₁) {v : Val t₀}
    (hv : v₀ = v) {idm : IdiomDef Val t₀}
    (hidm : IdiomDefGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + 2) idm v) :
    FGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + [t₀, t₁].length)
      (Tup.zip (as := [t₀]) (⟨.var v₀, .var b, .none, none, idm⟩, ()) (v, ()) ++ G) := by
  refine (hG.upd_all (ts := [t₀, t₁]) (v₀, v₁, ())).cons
    ⟨hv, ?_, Nat.lt_succ_of_lt (Nat.lt_succ_self b), ExtDefGood.none, trivial, hidm⟩
  change (fupdTup (fupd ρ b v₀) (b + 1) (ts := [t₁]) (v₁, ())) t₀ b = v
  rw [fupdTup_lt (fupd ρ b v₀) (ts := [t₁]) (v₁, ()) (Nat.lt_succ_self b), fupd_eq, hv]

theorem FGood.cons_two_second {ρ : FEnv} {b : Nat} {G : Ctx (FVal Val) Val}
    (hG : FGood ρ b G) (t₀ t₁ : Ty) (v₀ : Val t₀) (v₁ : Val t₁) {v : Val t₁}
    (hv : v₁ = v) {idm : IdiomDef Val t₁}
    (hidm : IdiomDefGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + 2) idm v) :
    FGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + [t₀, t₁].length)
      (Tup.zip (as := [t₁]) (⟨.var v₁, .var (b + 1), .none, none, idm⟩, ()) (v, ()) ++ G) := by
  refine (hG.upd_all (ts := [t₀, t₁]) (v₀, v₁, ())).cons
    ⟨hv, ?_, Nat.lt_succ_self (b + 1), ExtDefGood.none, trivial, hidm⟩
  dsimp only [FKey.fev, fupdTup]; rw [fupd_eq, hv]

private theorem argKeyGood_two_second {ρ : FEnv} {b : Nat} (t₀ t₁ : Ty)
    (v₀ : Val t₀) (v₁ : Val t₁) :
    ArgKeyGood (fupdTup ρ b (ts := [t₀, t₁]) (v₀, v₁, ())) (b + 2) (.var v₁) (.var (b + 1)) :=
  ⟨by dsimp only [FKey.fev, fupdTup, Arg.val]; rw [fupd_eq], Nat.lt_succ_self (b + 1)⟩

private theorem matchMul128LoOr_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {u w : Arg Val i64} (hm : matchMul128LoOr? a₁ b₁ = some (u, w)) :
    u.val * w.val = a₂.val ||| b₂.val ∧ u.val * w.val = a₂.val + b₂.val := by
  dsimp only [matchMul128LoOr?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm; generalize b₁.fidiom = fb at hbi hm
  cases fa with
  | p00Lo32 u0 w0 uk wk =>
    cases fb with
    | midShl32 u' w' uk' wk' =>
      obtain ⟨hcond, heq⟩ := ite_some_eq_some hm
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
      rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
      obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
      rw [hva, hvb, hueq, hweq]
      exact ⟨(mul128_lo_or_eq u0.val w0.val).symm, (mul128_lo_add_eq u0.val w0.val).symm⟩
    | _ => cases hm
  | midShl32 u0 w0 uk wk =>
    cases fb with
    | p00Lo32 u' w' uk' wk' =>
      obtain ⟨hcond, heq⟩ := ite_some_eq_some hm
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
      rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
      obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
      rw [hva, hvb, hueq, hweq, BitVec.or_comm, BitVec.add_comm]
      exact ⟨(mul128_lo_or_eq u0.val w0.val).symm, (mul128_lo_add_eq u0.val w0.val).symm⟩
    | _ => cases hm
  | _ => cases hm

private theorem matchMul128Add_hi_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {h0 h1 h2 h3 : Bool} {u0 w0 : Arg Val i64} {uk wk : FKey i64}
    (hpa : asHiPart? a₁.fidiom = some (h0, h1, h2, h3, u0, w0, uk, wk))
    {isHi : Bool} {u w : Arg Val i64}
    (hm : matchMul128Add? (.var ⟨a₁.fout, a₁.fkey, .none, none,
        (.hiPart h0 h1 h2 h3 u0 w0 uk wk : BitsIdiom Val 64)⟩) b₁ = some (isHi, u, w)) :
    if isHi then BitVec.ofNat 64 (u.val.toNat * w.val.toNat / 2 ^ 64) = a₂.val + b₂.val
    else u.val * w.val = a₂.val + b₂.val := by
  dsimp only [matchMul128Add?, matchMul128LoOr?] at hm
  have hf1 : (Arg.var ⟨a₁.fout, a₁.fkey, .none, none,
      (.hiPart h0 h1 h2 h3 u0 w0 uk wk : BitsIdiom Val 64)⟩).fidiom =
      .hiPart h0 h1 h2 h3 u0 w0 uk wk := rfl
  rw [hf1] at hm; dsimp only at hm
  have hpa1 : asHiPart? (.hiPart h0 h1 h2 h3 u0 w0 uk wk) =
      some (h0, h1, h2, h3, u0, w0, uk, wk) := rfl
  rw [hpa1] at hm
  cases hpb : asHiPart? b₁.fidiom with
  | none => rw [hpb] at hm; cases hm
  | some pb =>
    rcases pb with ⟨k0, k1, k2, k3, _, _, uk', wk'⟩
    rw [hpb] at hm; dsimp only at hm
    obtain ⟨hcond, hm⟩ := ite_opt_eq_some hm
    cases hcb : combineCrossBits? (uk == wk) h1 h2 k1 k2 with
    | none => rw [hcb] at hm; cases hm
    | some rr =>
      rcases rr with ⟨r1, r2⟩; rw [hcb] at hm
      obtain ⟨hall, heq⟩ := ite_some_eq_some hm
      rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true] at hall
      rcases hall with ⟨⟨⟨hr0, hr1⟩, hr2⟩, hr3⟩
      have hadm : add64MulIdiom? a₁ b₁ = some (.hiPart true true true true u0 w0 uk wk) := by
        dsimp only [add64MulIdiom?]; rw [hpa, hpb]
        dsimp only; rw [hcond, ite_eq_left rfl, hcb, hr0, hr1, hr2, hr3]
      obtain ⟨hsum, _, _⟩ := add64MulIdiom_good hG ha hb hadm
      rw [ite_eq_left rfl, hsum, mul128_hi_eq]

private theorem matchMul128Add_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) i64} {a₂ b₂ : Arg Val i64}
    (ha : ArgRel G i64 a₁ a₂) (hb : ArgRel G i64 b₁ b₂)
    {isHi : Bool} {u w : Arg Val i64} (hm : matchMul128Add? a₁ b₁ = some (isHi, u, w)) :
    if isHi then BitVec.ofNat 64 (u.val.toNat * w.val.toNat / 2 ^ 64) = a₂.val + b₂.val
    else u.val * w.val = a₂.val + b₂.val := by
  dsimp only [matchMul128Add?] at hm
  cases hlo : matchMul128LoOr? a₁ b₁ with
  | some uw =>
    rw [hlo] at hm; rcases uw with ⟨u', w'⟩; cases hm; exact (matchMul128LoOr_sound hG ha hb hlo).2
  | none =>
    rw [hlo] at hm; dsimp only at hm
    have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
    cases hfa : a₁.fidiom with
    | mulSame32 isH _ _ _ _ =>
      rw [hfa] at hai hm
      cases isH with
      | true => exact matchMul128Add_hi_sound hG ha hb (by rw [hfa]; rfl) (by
          dsimp only [matchMul128Add?, matchMul128LoOr?]; exact hm)
      | false =>
        generalize b₁.fidiom = fb at hbi hm
        cases fb with
        | crossShl32 _ _ _ _ =>
          obtain ⟨hcond, heq⟩ := ite_some_eq_some hm
          rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
          rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
          obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
          rw [ite_eq_right Bool.false_ne_true, hva, hvb, hueq, hweq, mul128_lo_cross_eq]
        | _ => dsimp only [asHiPart?] at hm; cases hm
    | crossShl32 _ _ _ _ =>
      rw [hfa] at hai hm; generalize b₁.fidiom = fb at hbi hm
      cases fb with
      | mulSame32 isH _ _ _ _ =>
        cases isH with
        | true => dsimp only [asHiPart?] at hm; cases hm
        | false =>
          obtain ⟨hcond, heq⟩ := ite_some_eq_some hm
          rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
          obtain ⟨huk, hwk⟩ := Bool.and_eq_true_iff.mp hcond
          rcases hai with ⟨hva, hu, hw⟩; rcases hbi with ⟨hvb, hu', hw'⟩
          obtain ⟨hueq, hweq⟩ := argKeyGood_pair_eq hu hw hu' hw' huk hwk
          rw [ite_eq_right Bool.false_ne_true, hva, hvb, hueq, hweq, BitVec.add_comm,
            mul128_lo_cross_eq]
      | _ => dsimp only [asHiPart?] at hm; cases hm
    | hiPart _ _ _ _ _ _ _ _ =>
      rw [hfa] at hm; exact matchMul128Add_hi_sound hG ha hb (by rw [hfa]; rfl) (by
        dsimp only [matchMul128Add?, matchMul128LoOr?]; exact hm)
    | _ => rw [hfa] at hm; dsimp only [asHiPart?] at hm; cases hm

private inductive AddcInInv {n : Nat} (afout bfout : Arg Val (.bits n))
    (afkey bfkey : FKey (.bits n)) :
    BitsIdiom Val n → BitsIdiom Val n → AddcInMatch Val n → Prop
  | chainL {x y xk yk cout c1Key hpos cin cink} :
      AddcInInv afout bfout afkey bfkey (.addcSum x y xk yk cout c1Key) (.ofBoolVal hpos cin cink)
        (.chain x y cin afkey c1Key)
  | chainR {x y xk yk cout c1Key hpos cin cink} :
      AddcInInv afout bfout afkey bfkey (.ofBoolVal hpos cin cink) (.addcSum x y xk yk cout c1Key)
        (.chain x y cin bfkey c1Key)
  | plainL {x y xk yk hpos cin cink} :
      AddcInInv afout bfout afkey bfkey (.addPlain x y xk yk) (.ofBoolVal hpos cin cink)
        (.plain x y cin)
  | plainR {x y xk yk hpos cin cink} :
      AddcInInv afout bfout afkey bfkey (.ofBoolVal hpos cin cink) (.addPlain x y xk yk)
        (.plain x y cin)
  | addOfL {hpos x xk cin cink fb} :
      AddcInInv afout bfout afkey bfkey (.addOfBool hpos x xk cin cink) fb (.plain x bfout cin)
  | addOfR {hpos x xk cin cink fa} :
      AddcInInv afout bfout afkey bfkey fa (.addOfBool hpos x xk cin cink) (.plain afout x cin)

private theorem matchAddcIn?_inv {n : Nat} {a b : Arg (FVal Val) (.bits n)} {m : AddcInMatch Val n}
    (hm : matchAddcIn? n a b = some m) :
    AddcInInv a.fout b.fout a.fkey b.fkey a.fidiom b.fidiom m := by
  dsimp only [matchAddcIn?] at hm
  generalize a.fidiom = fa at hm ⊢; generalize b.fidiom = fb at hm ⊢
  refine matchAddcIn?._sparseCasesOn_1
    (motive := fun k fa' => ∀ (h : n = k), HEq fa fa' →
      AddcInInv a.fout b.fout a.fkey b.fkey fa fb m)
    fa ?_ ?_ ?_ ?_ ?_ rfl HEq.rfl
  · intro _ _ _ _ _ _ _ rfl heq; cases eq_of_heq heq
    cases fb with
    | ofBoolVal _ _ _ => cases hm; exact .chainL
    | addOfBool _ _ _ _ _ => cases hm; exact .addOfR
    | _ => cases hm
  · intro _ _ _ _ rfl heq; cases eq_of_heq heq
    cases fb with
    | addcSum _ _ _ _ _ _ => cases hm; exact .chainR
    | addPlain _ _ _ _ => cases hm; exact .plainR
    | addOfBool _ _ _ _ _ => cases hm; exact .addOfR
    | _ => cases hm
  · intro _ _ _ _ _ rfl heq; cases eq_of_heq heq
    cases fb with
    | ofBoolVal _ _ _ => cases hm; exact .plainL
    | addOfBool _ _ _ _ _ => cases hm; exact .addOfR
    | _ => cases hm
  · intro _ _ _ _ _ _ rfl heq; cases eq_of_heq heq; cases hm; exact .addOfL
  · intro hnot _ _
    unfold matchAddcIn?.match_1 at hm
    rw [matchAddcIn?._sparseCasesOn_1.else_eq (h := hnot)] at hm
    cases fb with
    | addOfBool _ _ _ _ _ => cases hm; exact .addOfR
    | _ => cases hm

private theorem matchAddcIn_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (n : Nat) {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {m : AddcInMatch Val n} :
    matchAddcIn? n a₁ b₁ = some m →
    match m with
    | .plain x y cin => x.val + y.val + BitVec.ofNat n cin.val.toNat = a₂.val + b₂.val
    | .chain x y cin s1Key c1Key =>
      0 < n ∧ x.val + y.val + BitVec.ofNat n cin.val.toNat = a₂.val + b₂.val ∧
      s1Key.fev ρ = x.val + y.val ∧ s1Key.FLt b ∧
      (c1Key.fev ρ || decide (2 ^ n ≤ (x.val + y.val).toNat + cin.val.toNat)) =
        decide (2 ^ n ≤ x.val.toNat + y.val.toNat + cin.val.toNat) ∧ c1Key.FLt b := by
  intro hm
  have hinv := matchAddcIn?_inv hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hinv; generalize b₁.fidiom = fb at hbi hinv
  cases hinv with
  | chainL =>
    rcases hai with ⟨hva, hcout, _, _, hc1⟩; rcases hbi with ⟨hpos, hvb, _⟩
    refine ⟨hpos, by rw [hva, hvb], (ha.fkey_ev hG).trans hva, ha.fkey_FLt hG, ?_, hc1.2⟩
    rw [hc1.1, hcout, addc_chain_carry_eq]
  | chainR =>
    rcases hai with ⟨hpos, hva, _⟩; rcases hbi with ⟨hvb, hcout, _, _, hc1⟩
    refine ⟨hpos, by rw [hva, hvb, BitVec.add_comm (BitVec.ofNat n _)],
      (hb.fkey_ev hG).trans hvb, hb.fkey_FLt hG, ?_, hc1.2⟩
    rw [hc1.1, hcout, addc_chain_carry_eq]
  | plainL =>
    rcases hai with ⟨hva, _, _⟩; rcases hbi with ⟨_, hvb, _⟩; rw [hva, hvb]
  | plainR =>
    rcases hai with ⟨_, hva, _⟩; rcases hbi with ⟨hvb, _, _⟩
    rw [hva, hvb, BitVec.add_comm (BitVec.ofNat n _)]
  | addOfL =>
    dsimp only; rcases hai with ⟨_, hva, _, _⟩; rw [hva, hb.fout_val hG]; ac_rfl
  | addOfR =>
    dsimp only; rcases hbi with ⟨_, hvb, _, _⟩; rw [ha.fout_val hG, hvb]; ac_rfl

private theorem matchSubbIn?_subPair {n : Nat} {a b : Arg (FVal Val) (.bits n)}
    {x0 y0 x y : Arg Val (.bits n)} {xk yk : FKey (.bits n)} {bin : Arg Val .bool}
    (hm : matchSubbIn? n (.var ⟨a.fout, a.fkey, .none, none,
      (.subPlain x0 y0 xk yk : BitsIdiom Val n)⟩) b = some (x, y, bin)) :
    x = x0 ∧ y = y0 ∧ ∃ hpos bink, b.fidiom = .ofBoolVal hpos bin bink := by
  dsimp only [matchSubbIn?] at hm
  have h1 : (Arg.var ⟨a.fout, a.fkey, .none, none,
      (.subPlain x0 y0 xk yk : BitsIdiom Val n)⟩).fidiom = .subPlain x0 y0 xk yk := rfl
  rw [h1] at hm; dsimp only [asSubPair?] at hm
  generalize b.fidiom = fb at hm ⊢
  cases fb with
  | ofBoolVal hpos bin0 bink => cases hm; exact ⟨rfl, rfl, hpos, bink, rfl⟩
  | _ => cases hm

private theorem matchSubbIn_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) (n : Nat) {a₁ b₁ : Arg (FVal Val) (.bits n)}
    {a₂ b₂ : Arg Val (.bits n)} (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂)
    {x y : Arg Val (.bits n)} {bin : Arg Val .bool}
    (hm : matchSubbIn? n a₁ b₁ = some (x, y, bin)) :
    x.val - y.val - BitVec.ofNat n bin.val.toNat = a₂.val - b₂.val := by
  dsimp only [matchSubbIn?] at hm
  have hai : BitsIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm
  cases fa with
  | subPlain x0 y0 xk yk =>
    dsimp only [asSubPair?] at hm
    obtain ⟨rfl, rfl, _, _, hfb⟩ := matchSubbIn?_subPair (a := a₁) (b := b₁) (x0 := x0) (y0 := y0)
      (xk := xk) (yk := yk) (by dsimp only [matchSubbIn?]; exact hm)
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG; rw [hfb] at hbi
    rw [hai.1, hbi.2.1]
  | subbDiff x0 y0 xk yk _ _ =>
    dsimp only [asSubPair?] at hm
    obtain ⟨rfl, rfl, _, _, hfb⟩ := matchSubbIn?_subPair (a := a₁) (b := b₁) (x0 := x0) (y0 := y0)
      (xk := xk) (yk := yk) (by dsimp only [matchSubbIn?]; exact hm)
    have hbi : BitsIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG; rw [hfb] at hbi
    rw [hai.1, hbi.2.1]
  | subOfBool _ _ _ _ _ =>
    dsimp only [asSubPair?] at hm; cases hm; rcases hai with ⟨_, hva, _, _⟩
    rw [hva, hb.fout_val hG, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
  | _ => cases hm

private theorem matchBoolOrSubbDir_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    {m : BoolOrSubbMatch Val} :
    matchBoolOrSubbDir? a₁ b₁ = some m →
    match m with
    | .mk _n x y bin =>
      decide (x.val.toNat < y.val.toNat + bin.val.toNat) = (a₂.val || b₂.val) := by
  intro hm
  dsimp only [matchBoolOrSubbDir?] at hm
  have hai : BoolIdiomGood ρ b a₁.fidiom a₂.val := ha.fidiom_good hG
  have hbi : BoolIdiomGood ρ b b₁.fidiom b₂.val := hb.fidiom_good hG
  generalize a₁.fidiom = fa at hai hm; generalize b₁.fidiom = fb at hbi hm
  cases fa with
  | borrow1 n x y xk yk =>
    cases fb with
    | borrow2 n' x' y' xk' yk' bin bink =>
      obtain ⟨hnn, hm⟩ := dite_opt_eq_some hm; subst hnn
      obtain ⟨hcond, rfl⟩ := ite_some_eq_some hm
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨_, hxk⟩, hyk⟩
      rcases hai with ⟨hva, hx, hy⟩; rcases hbi with ⟨hvb, hx', hy', _⟩
      obtain ⟨hxeq, hyeq⟩ := argKeyGood_pair_eq hx hy hx' hy' hxk hyk
      rw [hva, hvb, hxeq, hyeq, subb_chain_borrow_eq]
    | _ => cases hm
  | _ => cases hm

private theorem matchBoolOrSubb_sound {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) .bool} {a₂ b₂ : Arg Val .bool}
    (ha : ArgRel G .bool a₁ a₂) (hb : ArgRel G .bool b₁ b₂)
    {m : BoolOrSubbMatch Val} (hm : matchBoolOrSubb? a₁ b₁ = some m) :
    match m with
    | .mk _n x y bin =>
      decide (x.val.toNat < y.val.toNat + bin.val.toNat) = (a₂.val || b₂.val) := by
  dsimp only [matchBoolOrSubb?] at hm
  cases hd : matchBoolOrSubbDir? a₁ b₁ with
  | some _ => rw [hd] at hm; cases hm; exact matchBoolOrSubbDir_sound hG ha hb hd
  | none =>
    rw [hd] at hm; have hrev := matchBoolOrSubbDir_sound hG hb ha hm; cases m; rwa [Bool.or_comm]

private theorem idiomEmit?_add_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b n : Nat}
    (hG : FGood ρ b G) {a₁ b₁ : Arg (FVal Val) (.bits n)} {a₂ b₂ : Arg Val (.bits n)}
    (ha : ArgRel G (.bits n) a₁ a₂) (hb : ArgRel G (.bits n) b₁ b₂) (want2 : Bool)
    {step : FoldEmit Val [.bits n]}
    (hidm : ({ code := .add (.bits n), args := (a₁, b₁, ()) } : Op (FVal Val) [.bits n]).idiomEmit?
      b want2 = some step) {P : Tup Val [.bits n] → Prop} (hw : P (a₂.val + b₂.val, ())) :
    step.op.wp fun xs =>
      ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + step.ts'.length)
        (Tup.zip (step.wrap xs) ys ++ G) := by
  dsimp only [Op.idiomEmit?] at hidm
  cases hms : matchMul128AddStep? b n a₁ b₁ with
  | some step' =>
    rw [hms] at hidm; cases hidm
    by_cases hn64 : n = 64
    · subst hn64; delta matchMul128AddStep? andBitsIdiom.match_1 at hms; dsimp only at hms
      cases hm : matchMul128Add? a₁ b₁ with
      | none => rw [hm] at hms; cases hms
      | some r =>
        rcases r with ⟨isHi, u, w⟩; rw [hm] at hms; have hsnd := matchMul128Add_sound hG ha hb hm
        cases isHi <;> cases hms <;> (dsimp only [Op.wp, op2, vals]; rw [OpCode.wp_umulw])
        · exact ⟨_, hw, FGood.cons_two_first hG i64 i64 _ _ hsnd (idm := IdiomDef.none) trivial⟩
        · exact ⟨_, hw, FGood.cons_two_second hG i64 i64 _ _ hsnd (idm := IdiomDef.none) trivial⟩
    · rw [show matchMul128AddStep? b n a₁ b₁ = none by
        delta matchMul128AddStep? andBitsIdiom.match_1
        exact dite_eq_right_of_eq_false (eq_false hn64)] at hms; cases hms
  | none =>
    rw [hms] at hidm; obtain ⟨_, hidm⟩ := ite_opt_eq_some hidm
    cases hac : matchAddcIn? n a₁ b₁ with
    | some m =>
      rw [hac] at hidm; have hsnd := matchAddcIn_sound hG n ha hb hac
      cases m with
      | plain x y cin =>
        cases hidm; dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_addc]
        exact ⟨_, hw, FGood.cons_two_first hG (.bits n) .bool _ _ hsnd
          (idm := IdiomDef.none) trivial⟩
      | chain x y cin s1Key c1Key =>
        cases hidm; rcases hsnd with ⟨hn, hsum, hs1, hs1lt, hc1, hc1lt⟩
        dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_addc]
        let v₀ := x.val + y.val + BitVec.ofNat n cin.val.toNat
        let v₁ := decide (2 ^ n ≤ x.val.toNat + y.val.toNat + cin.val.toNat)
        refine ⟨_, hw, FGood.cons_two_first hG (.bits n) .bool v₀ v₁ hsum ?_⟩
        exact ⟨x.val + y.val, cin.val, hn, hsum.symm,
          (FKey.fev_fupdTup (ts := [.bits n, .bool]) (v₀, v₁, ()) hs1lt).trans hs1, hs1lt.add,
          by rw [FKey.fev_fupdTup (ts := [.bits n, .bool]) (v₀, v₁, ()) hc1lt]; exact hc1,
          hc1lt.add, argKeyGood_two_second (.bits n) .bool v₀ v₁⟩
    | none =>
      rw [hac] at hidm; obtain ⟨_, rfl⟩ := ite_some_eq_some hidm
      dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_addc, Arg.val_imm, Bool.toNat_false]
      let v₀ := a₁.fout.val + b₁.fout.val + BitVec.ofNat n 0
      let v₁ := decide (2 ^ n ≤ a₁.fout.val.toNat + b₁.fout.val.toNat + 0)
      refine ⟨_, hw, FGood.cons_two_first hG (.bits n) .bool v₀ v₁
        (by dsimp only [v₀]; rw [ha.fout_val hG, hb.fout_val hG]; simp) ?_⟩
      exact ⟨by rw [ha.fout_val hG, hb.fout_val hG], by simp,
        (ha.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
        (hb.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
        argKeyGood_two_second (.bits n) .bool v₀ v₁⟩

private theorem idiomEmit?_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (want2 : Bool) {step : FoldEmit Val ts}
    (hidm : ({ code := code, args := args₁ } : Op (FVal Val) ts).idiomEmit? b want2 = some step)
    {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    step.op.wp fun xs =>
      ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + step.ts'.length)
        (Tup.zip (step.wrap xs) ys ++ G) := by
  refine opCode_idiomEmit_cases code
    (P := fun {sig ts} c => ∀ {args₁ args₂} (_ : TRel (ArgRel G) args₁ args₂)
      {step} (_ : ({ code := c, args := args₁ } : Op (FVal Val) ts).idiomEmit? b want2 = some step)
      {P} (_ : c.wp (vals args₂) P), step.op.wp fun xs =>
        ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + step.ts'.length) (Tup.zip (step.wrap xs) ys ++ G))
    ?_ ?_ ?_ ?_ ?_ ?_ hargs hidm hw
  · intro w ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs step hidm P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.idiomEmit?] at hidm
    by_cases hw64 : w = 64
    · subst hw64; delta matchMul128LoOrStep? andBitsIdiom.match_1 at hidm; dsimp only at hidm
      cases hm : matchMul128LoOr? a₁ b₁ with
      | none => rw [hm] at hidm; cases hidm
      | some uw =>
        rcases uw with ⟨u, w⟩; rw [hm] at hidm; cases hidm
        dsimp only [vals] at hw; rw [OpCode.wp_or] at hw; dsimp only [lift2] at hw
        dsimp only [Op.wp, op2, vals]; rw [OpCode.wp_umulw]
        exact ⟨_, hw, FGood.cons_two_first hG i64 i64 _ _ (matchMul128LoOr_sound hG ha hb hm).1
          (idm := IdiomDef.none) trivial⟩
    · rw [show matchMul128LoOrStep? b w a₁ b₁ = none by
        delta matchMul128LoOrStep? andBitsIdiom.match_1
        exact dite_eq_right_of_eq_false (eq_false hw64)] at hidm; cases hidm
  · intro ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs step hidm P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.idiomEmit?] at hidm
    cases hm : matchBoolOrSubb? a₁ b₁ with
    | none => rw [hm] at hidm; cases hidm
    | some m =>
      rw [hm] at hidm; have hbor := matchBoolOrSubb_sound hG ha hb hm
      rcases m with ⟨n, x, y, bin⟩; cases hidm
      dsimp only [vals] at hw; rw [OpCode.wp_or] at hw; dsimp only [lift2] at hw
      dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_subb]
      exact ⟨_, hw, FGood.cons_two_second hG (.bits n) .bool _ _ hbor
        (idm := IdiomDef.none) trivial⟩
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs step hidm P hw
    obtain ⟨ha, hb⟩ := trel2' hargs
    dsimp only [vals] at hw; rw [OpCode.wp_add] at hw; dsimp only [lift2] at hw
    exact idiomEmit?_add_wp hG ha hb want2 hidm hw
  · intro n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs step hidm P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.idiomEmit?] at hidm
    dsimp only [vals] at hw; rw [OpCode.wp_sub] at hw; dsimp only [lift2] at hw
    obtain ⟨_, hidm⟩ := ite_opt_eq_some hidm
    cases hsb : matchSubbIn? n a₁ b₁ with
    | some m =>
      rcases m with ⟨x, y, bin⟩; rw [hsb] at hidm; cases hidm
      dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_subb]
      exact ⟨_, hw, FGood.cons_two_first hG (.bits n) .bool _ _ (matchSubbIn_sound hG n ha hb hsb)
        (idm := IdiomDef.none) trivial⟩
    | none =>
      rw [hsb] at hidm; obtain ⟨_, rfl⟩ := ite_some_eq_some hidm
      dsimp only [Op.wp, op3, vals]; simp only [OpCode.wp_subb, Arg.val_imm, Bool.toNat_false]
      let v₀ := a₁.fout.val - b₁.fout.val - BitVec.ofNat n 0
      let v₁ := decide (a₁.fout.val.toNat < b₁.fout.val.toNat + 0)
      refine ⟨_, hw, FGood.cons_two_first hG (.bits n) .bool v₀ v₁
        (by dsimp only [v₀]; rw [ha.fout_val hG, hb.fout_val hG]; simp) ?_⟩
      exact ⟨by rw [ha.fout_val hG, hb.fout_val hG], by simp,
        (ha.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
        (hb.argKeyGood hG).upd_all (ts := [.bits n, .bool]) (v₀, v₁, ()),
        argKeyGood_two_second (.bits n) .bool v₀ v₁⟩
  · intro o n ⟨a₁, b₁, ⟨⟩⟩ ⟨a₂, b₂, ⟨⟩⟩ hargs step hidm P hw
    obtain ⟨ha, hb⟩ := trel2' hargs; dsimp only [Op.idiomEmit?] at hidm
    dsimp only [vals] at hw; rw [OpCode.wp_cmp] at hw; dsimp only [liftCmp, cast_eq] at hw
    obtain ⟨_, hidm⟩ := ite_opt_eq_some hidm
    have hsubb : ∀ {x₁ y₁ : Arg (FVal Val) (.bits n)} {x₂ y₂ : Arg Val (.bits n)}
        (hx : ArgRel G (.bits n) x₁ x₂) (hy : ArgRel G (.bits n) y₁ y₂)
        {idm : BoolIdiom Val}, BoolIdiomGood ρ b idm (x₂.val.ult y₂.val) →
        P (x₂.val.ult y₂.val, ()) →
        (op3 (.subb n) x₁.fout y₁.fout (.imm false)).wp fun xs =>
          ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + [Ty.bits n, Ty.bool].length)
            (Tup.zip (⟨.var xs.2.1, .var (b + 1), .none, none, idm⟩, ()) ys ++ G) := by
      intro x₁ y₁ x₂ y₂ hx hy idm hid hP
      dsimp only [Op.wp, op3, vals]; rw [OpCode.wp_subb]; dsimp only [Arg.val_imm, Bool.toNat_false]
      have hbor : decide (x₁.fout.val.toNat < y₁.fout.val.toNat + 0) = x₂.val.ult y₂.val := by
        rw [hx.fout_val hG, hy.fout_val hG, Nat.add_zero,
          Bool.eq_iff_iff, decide_eq_true_eq, BitVec.ult_iff_toNat_lt]
      exact ⟨_, hP, FGood.cons_two_second hG (.bits n) .bool _ _ hbor
        (hid.upd_all (ts := [.bits n, .bool]) (_, _, ()))⟩
    cases o with
    | ult => cases hidm; exact hsubb ha hb (cmpBitsBoolIdiom_good hG .ult n ha hb) hw
    | ugt => cases hidm; exact hsubb hb ha (cmpBitsBoolIdiom_good hG .ugt n ha hb) hw
    | _ => cases hidm
  · intro _ _ c hnone _ _ _ _ hidm _ _; rw [hnone] at hidm; cases hidm

theorem OpRel.foldEmitCore_wp {G : Ctx (FVal Val) Val} {ρ : FEnv} {b : Nat}
    (hG : FGood ρ b G) {sig ts : List Ty} {code : OpCode sig ts}
    {args₁ : Tup (Arg (FVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) (want2 : Bool)
    {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    let step := ({ code := code, args := args₁ } : Op (FVal Val) ts).foldEmitCore b want2
    step.op.wp fun xs =>
      ∃ ys, P ys ∧ FGood (fupdTup ρ b xs) (b + step.ts'.length)
        (Tup.zip (step.wrap xs) ys ++ G) := by
  dsimp only [Op.foldEmitCore]
  cases hidm : ({ code := code, args := args₁ } : Op (FVal Val) ts).idiomEmit? b want2 with
  | some step => exact idiomEmit?_wp hG hargs want2 hidm hw
  | none =>
    dsimp only
    exact Op.wp_mono (fun xs ⟨hxs, hfg⟩ => ⟨xs, hxs, hfg⟩)
      (OpRel.foldRewrite_wp hG hargs hw)

end LeanQbe.T
