module

public import LeanQbe.T.WP
public import LeanQbe.T.Flat
public import LeanQbe.T.StepSimpAttr

/-!
# `[t_step_simp]` Simp Attribute & Core Typed-IR Step Rules (`StepSimp`)

Registers the `t_step_simp` simp attribute shared across Kraken target backends and typed-IR pass
proofs, and populates core target-independent step-simplification rules for:
1. Operand evaluation (`Arg.val`, `vals`) and leaf-wise scalar lifts (`lift1`, `lift2`, `lift3`,
   `liftCmp` on `.bool` and `.bits n`).
2. PHOAS weakest-precondition steps (`wp`, `Op.wp`, `op1`/`op2`/`op3`, and deterministic scalar/pair
   `OpCode.wp` reductions).
3. First-order `TFlat` denotation & de Bruijn lookup steps (`castTy`, `castListTy`, `pushTup`,
   `denoteArg`, `denoteArgs`, `lookupL`, and `wp (denote (.let_ ...) ...)`).

Every rule's left-hand side is headed by a `LeanQbe.T` IR/WP/Flat symbol, remaining strictly
disjoint from Kraken machine-instruction (`Directive.interp` / `Instr.interp`) goals.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.StepSimp

/-! ## 1. Operand, tuple, and scalar `lift*` evaluation -/

@[t_step_simp] theorem val_var {t : Ty} (v : Val t) : (Arg.var v).val = v := rfl
@[t_step_simp] theorem val_imm {t : Ty} (c : Val t) : (Arg.imm c : Arg Val t).val = c := rfl

@[t_step_simp] theorem vals_nil : vals (ts := []) () = () := rfl
@[t_step_simp] theorem vals_cons {t : Ty} {ts : List Ty}
    (a : Arg Val t) (as : Tup (Arg Val) ts) :
    vals (ts := t :: ts) (a, as) = (a.val, vals as) := rfl

@[t_step_simp] theorem lift1_bool (f : ∀ {n}, BitVec n → BitVec n) (g : Bool → Bool) (a : Bool) :
    lift1 f g .bool a = g a := rfl
@[t_step_simp] theorem lift1_bits (f : ∀ {n}, BitVec n → BitVec n) (g : Bool → Bool)
    (n : Nat) (a : BitVec n) :
    lift1 f g (.bits n) a = f a := rfl

@[t_step_simp] theorem lift2_bool (f : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool) (a b : Bool) :
    lift2 f g .bool a b = g a b := rfl
@[t_step_simp] theorem lift2_bits (f : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool) (n : Nat) (a b : BitVec n) :
    lift2 f g (.bits n) a b = f a b := rfl

@[t_step_simp] theorem lift3_bool (f : ∀ {n}, BitVec n → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool → Bool) (a b c : Bool) :
    lift3 f g .bool a b c = g a b c := rfl
@[t_step_simp] theorem lift3_bits (f : ∀ {n}, BitVec n → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool → Bool) (n : Nat) (a b c : BitVec n) :
    lift3 f g (.bits n) a b c = f a b c := rfl

@[t_step_simp] theorem liftCmp_bool (f : ∀ {n}, BitVec n → BitVec n → Bool)
    (g : Bool → Bool → Bool) (a b : Bool) :
    liftCmp f g .bool a b = g a b := rfl
@[t_step_simp] theorem liftCmp_bits (f : ∀ {n}, BitVec n → BitVec n → Bool)
    (g : Bool → Bool → Bool) (n : Nat) (a b : BitVec n) :
    liftCmp f g (.bits n) a b = f a b := rfl

/-! ## 2. PHOAS `wp` and `Op.wp` step equations -/

section WpSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

@[t_step_simp] theorem wp_let {ts : List Ty} (op : Op Val ts)
    (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ op k) m = op.wp (fun r => wp Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wp_let_op1 {t : Ty} {ts : List Ty} (c : OpCode [t] ts) (a : Arg Val t)
    (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ (op1 c a) k) m = c.wp (a.val, ()) (fun r => wp Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wp_let_op2 {t u : Ty} {ts : List Ty} (c : OpCode [t, u] ts)
    (a : Arg Val t) (b : Arg Val u) (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ (op2 c a b) k) m =
      c.wp (a.val, b.val, ()) (fun r => wp Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wp_let_op3 {t u w : Ty} {ts : List Ty} (c : OpCode [t, u, w] ts)
    (a : Arg Val t) (b : Arg Val u) (d : Arg Val w) (k : Tup Val ts → Expr Val Cont rs) :
    wp Γ Q X (.let_ (op3 c a b d) k) m =
      c.wp (a.val, b.val, d.val, ()) (fun r => wp Γ Q X (k r) m) := rfl

@[t_step_simp] theorem op1_wp {t : Ty} {ts : List Ty} (c : OpCode [t] ts) (a : Arg Val t)
    (post : Tup Val ts → Prop) :
    (op1 c a).wp post = c.wp (a.val, ()) post := rfl

@[t_step_simp] theorem op2_wp {t u : Ty} {ts : List Ty} (c : OpCode [t, u] ts)
    (a : Arg Val t) (b : Arg Val u) (post : Tup Val ts → Prop) :
    (op2 c a b).wp post = c.wp (a.val, b.val, ()) post := rfl

@[t_step_simp] theorem op3_wp {t u w : Ty} {ts : List Ty} (c : OpCode [t, u, w] ts)
    (a : Arg Val t) (b : Arg Val u) (d : Arg Val w) (post : Tup Val ts → Prop) :
    (op3 c a b d).wp post = c.wp (a.val, b.val, d.val, ()) post := rfl

@[t_step_simp] theorem wp_roAddr (sym : Sym) (k : Val i64 → Expr Val Cont rs) :
    wp Γ Q X (.roAddr sym k) m = False := rfl

@[t_step_simp] theorem wp_load (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs) :
    wp Γ Q X (.load t a k) m = (∃ v, loadVal m t a.val = some v ∧ wp Γ Q X (k v) m) := rfl

@[t_step_simp] theorem wp_store {t : Ty} (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val Cont rs) :
    wp Γ Q X (.store v a k) m =
      (storeOk m t a.val ∧ wp Γ Q X k (storeMem m t a.val v.val)) := rfl

@[t_step_simp] theorem wp_jnz (c : Arg Val .bool) (t e : Expr Val Cont rs) :
    wp Γ Q X (.jnz c t e) m =
      ((c.val = true → wp Γ Q X t m) ∧ (c.val = false → wp Γ Q X e m)) := rfl

@[t_step_simp] theorem wp_jump {ts : List Ty} (j : Cont ts) (args : Tup (Arg Val) ts) :
    wp Γ Q X (.jump j args) m = j (vals args) m := rfl

@[t_step_simp] theorem wp_ret (vs : Tup (Arg Val) rs) :
    wp Γ Q X (.ret vs) m = Q (vals vs) m := rfl

@[t_step_simp] theorem wp_exit (f : Sym) {as : List Ty} (args : Tup (Arg Val) as) :
    wp Γ Q X (.exit f args) m = X f as (vals args) m := rfl

@[t_step_simp] theorem wp_hlt : wp Γ Q X (.hlt : Expr Val Cont rs) m = False := rfl

end WpSteps

/-! ## 3. `OpCode.wp` step equations -/

@[t_step_simp] theorem opc_copy (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.copy t) args post = post (args.1, ()) := rfl

@[t_step_simp] theorem opc_add (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.add t) args post = post (lift2 (· + ·) (· ^^ ·) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_sub (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.sub t) args post = post (lift2 (· - ·) (· ^^ ·) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_mul (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.mul t) args post = post (lift2 (· * ·) (· && ·) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_neg (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.neg t) args post = post (lift1 (- ·) id t args.1, ()) := rfl

@[t_step_simp] theorem opc_and (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.and t) args post = post (lift2 (· &&& ·) (· && ·) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_or (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.or t) args post = post (lift2 (· ||| ·) (· || ·) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_xor (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.xor t) args post = post (lift2 (· ^^^ ·) (· ^^ ·) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_not (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.not t) args post = post (lift1 (~~~ ·) (! ·) t args.1, ()) := rfl

@[t_step_simp] theorem opc_ternlog (t : Ty) (imm : BitVec 8) (args : Tup Val [t, t, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.ternlog t imm) args post =
      post (lift3 (fun x y z => ternaryLogic x y z imm)
        (fun x y z => ternaryLogicBool x y z imm) t args.1 args.2.1 args.2.2.1, ()) := rfl

@[t_step_simp] theorem opc_shl (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.shl t) args post =
      post (lift2 (fun {n} x y => x <<< (y.toNat % n)) (fun x _ => x) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_lshr (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.lshr t) args post =
      post (lift2 (fun {n} x y => x >>> (y.toNat % n)) (fun x _ => x) t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_ashr (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.ashr t) args post =
      post (lift2 (fun {n} x y => x.sshiftRight (y.toNat % n)) (fun x _ => x) t
        args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_rotl (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.rotl t) args post =
      post (lift2 (fun {n} x y => x.rotateLeft (y.toNat % n)) (fun x _ => x) t
        args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_rotr (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.rotr t) args post =
      post (lift2 (fun {n} x y => x.rotateRight (y.toNat % n)) (fun x _ => x) t
        args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_fshl (n : Nat) (args : Tup Val [.bits n, .bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.fshl n) args post =
      post ((((args.1 ++ args.2.1) <<< (args.2.2.1.toNat % n)).extractLsb' n n), ()) := rfl

@[t_step_simp] theorem opc_fshr (n : Nat) (args : Tup Val [.bits n, .bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.fshr n) args post =
      post ((((args.1 ++ args.2.1) >>> (args.2.2.1.toNat % n)).extractLsb' 0 n), ()) := rfl

@[t_step_simp] theorem opc_bswap (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.bswap t) args post = post (lift1 bswapBits id t args.1, ()) := rfl

@[t_step_simp] theorem opc_clz (n : Nat) (args : Tup Val [.bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.clz n) args post = post (args.1.clz, ()) := rfl

@[t_step_simp] theorem opc_cls (n : Nat) (args : Tup Val [.bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.cls n) args post =
      post ((if args.1.msb then (~~~args.1).clz else args.1.clz) - 1#n, ()) := rfl

@[t_step_simp] theorem opc_rbit (n : Nat) (args : Tup Val [.bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.rbit n) args post = post (args.1.reverse, ()) := rfl

@[t_step_simp] theorem opc_ctz (n : Nat) (args : Tup Val [.bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.ctz n) args post = post (args.1.reverse.clz, ()) := rfl

@[t_step_simp] theorem opc_popcnt (n : Nat) (args : Tup Val [.bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.popcnt n) args post = post (args.1.cpop, ()) := rfl

@[t_step_simp] theorem opc_cmp (o : CmpOp) (t : Ty) {m : Ty} (h : m = t.mask)
    (args : Tup Val [t, t]) (post : Tup Val [m] → Prop) :
    OpCode.wp (.cmp o t m h) args post =
      post (cast (congrArg (fun u => Tup Val [u]) h.symm)
        (liftCmp o.evalBits o.evalBool t args.1 args.2.1, ())) := by
  subst h; rfl

@[t_step_simp] theorem opc_select (t : Ty) (args : Tup Val [.bool, t, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.select t) args post =
      post (if args.1 then args.2.1 else args.2.2.1, ()) := rfl

@[t_step_simp] theorem opc_zext (m n : Nat) (args : Tup Val [.bits m])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.zext m n) args post = post (args.1.setWidth n, ()) := rfl

@[t_step_simp] theorem opc_sext (m n : Nat) (args : Tup Val [.bits m])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.sext m n) args post = post (args.1.signExtend n, ()) := rfl

@[t_step_simp] theorem opc_trunc (m n : Nat) (args : Tup Val [.bits m])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.trunc m n) args post = post (args.1.setWidth n, ()) := rfl

@[t_step_simp] theorem opc_ofBool (n : Nat) (args : Tup Val [.bool])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.ofBool n) args post = post (BitVec.ofNat n args.1.toNat, ()) := rfl

@[t_step_simp] theorem opc_addc (n : Nat) (args : Tup Val [.bits n, .bits n, .bool])
    (post : Tup Val [.bits n, .bool] → Prop) :
    OpCode.wp (.addc n) args post =
      post (args.1 + args.2.1 + BitVec.ofNat n args.2.2.1.toNat,
        decide (2 ^ n ≤ args.1.toNat + args.2.1.toNat + args.2.2.1.toNat), ()) := rfl

@[t_step_simp] theorem opc_subb (n : Nat) (args : Tup Val [.bits n, .bits n, .bool])
    (post : Tup Val [.bits n, .bool] → Prop) :
    OpCode.wp (.subb n) args post =
      post (args.1 - args.2.1 - BitVec.ofNat n args.2.2.1.toNat,
        decide (args.1.toNat < args.2.1.toNat + args.2.2.1.toNat), ()) := rfl

@[t_step_simp] theorem opc_umulw (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n, .bits n] → Prop) :
    OpCode.wp (.umulw n) args post =
      post (args.1 * args.2.1, BitVec.ofNat n (args.1.toNat * args.2.1.toNat / 2 ^ n), ()) := rfl

@[t_step_simp] theorem opc_smulw (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n, .bits n] → Prop) :
    OpCode.wp (.smulw n) args post =
      post (args.1 * args.2.1,
        (BitVec.ofInt (n + n) (args.1.toInt * args.2.1.toInt)).extractLsb' n n, ()) := rfl

@[t_step_simp] theorem opc_udiv (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.udiv n) args post = (args.2.1 ≠ 0 ∧ post (args.1 / args.2.1, ())) := rfl

@[t_step_simp] theorem opc_sdiv (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.sdiv n) args post =
      (sdivDefined args.1 args.2.1 = true ∧ post (args.1.sdiv args.2.1, ())) := rfl

@[t_step_simp] theorem opc_urem (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.urem n) args post = (args.2.1 ≠ 0 ∧ post (args.1 % args.2.1, ())) := rfl

@[t_step_simp] theorem opc_srem (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.srem n) args post =
      (sdivDefined args.1 args.2.1 = true ∧ post (args.1.srem args.2.1, ())) := rfl

@[t_step_simp] theorem opc_udiv0 (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.udiv0 n) args post =
      post (if args.2.1 = 0 then 0 else args.1 / args.2.1, ()) := rfl

@[t_step_simp] theorem opc_sdiv0 (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.sdiv0 n) args post =
      post (if args.2.1 = 0 then 0 else args.1.sdiv args.2.1, ()) := rfl

@[t_step_simp] theorem opc_urem0 (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.urem0 n) args post = post (args.1 % args.2.1, ()) := rfl

@[t_step_simp] theorem opc_srem0 (n : Nat) (args : Tup Val [.bits n, .bits n])
    (post : Tup Val [.bits n] → Prop) :
    OpCode.wp (.srem0 n) args post = post (args.1.srem args.2.1, ()) := rfl

@[t_step_simp] theorem opc_mkpair (a b : Ty) (args : Tup Val [a, b])
    (post : Tup Val [.pair a b] → Prop) :
    OpCode.wp (.mkpair a b) args post = post ((args.1, args.2.1), ()) := rfl

@[t_step_simp] theorem opc_unpair (a b : Ty) (args : Tup Val [.pair a b])
    (post : Tup Val [a, b] → Prop) :
    OpCode.wp (.unpair a b) args post = post (args.1.1, args.1.2, ()) := rfl

@[t_step_simp] theorem opc_prefetch (loc : PrefetchHint) (args : Tup Val [i64])
    (post : Tup Val [] → Prop) :
    OpCode.wp (.prefetch loc) args post = post () := rfl

@[t_step_simp] theorem opc_declassify (t : Ty) (args : Tup Val [t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.declassify t) args post = post (args.1, ()) := rfl

/-! ## 4. `TFlat` denotation and de Bruijn lookup step rules -/

@[t_step_simp] theorem castTy_self {f : Ty → Type} :
    (t : Ty) → (v : f t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ => dite_eq_left rfl
  | .float _, _ => dite_eq_left rfl
  | .pair a b, _ => by
    dsimp only [castTy]
    cases tyDecEq a a with
    | isFalse h => exact absurd rfl h
    | isTrue eq1 =>
      cases tyDecEq b b with
      | isFalse h => exact absurd rfl h
      | isTrue eq2 => cases eq1; cases eq2; rfl

@[t_step_simp] theorem castListTy_self {f : List Ty → Type} (ts : List Ty) (v : f ts) :
    castListTy ts ts v = some v := by
  dsimp only [castListTy]
  cases listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue eq => cases eq; rfl

@[t_step_simp] theorem pushTup_nil {α : Type} {f : α → Type} (acc : List ((a : α) × f a)) :
    pushTup (as := []) () acc = acc := rfl

@[t_step_simp] theorem pushTup_cons {α : Type} {f : α → Type} {a : α} {as : List α}
    (x : f a) (xs : Tup f as) (acc : List ((u : α) × f u)) :
    pushTup (as := a :: as) (x, xs) acc = pushTup xs (⟨a, x⟩ :: acc) := rfl

@[t_step_simp] theorem denoteArg_imm {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t : Ty} (c : Val t) :
    denoteArg vs (.imm c) = some (.imm c) := rfl

@[t_step_simp] theorem denoteArg_var0 {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t : Ty} (v : V t) :
    denoteArg (⟨t, v⟩ :: vs) (.var 0) = some (.var v) := by
  dsimp only [denoteArg, lookupV, listGet?]
  rw [castTy_self]

@[t_step_simp] theorem denoteArg_var_succ {V : Ty → Type} (p : (t : Ty) × V t)
    (vs : List ((t : Ty) × V t)) {t : Ty} (i : Nat) :
    denoteArg (p :: vs) (.var i.succ : Arg K t) = denoteArg vs (.var i) := rfl

@[t_step_simp] theorem denoteArgs_nil {V : Ty → Type} (vs : List ((t : Ty) × V t)) :
    denoteArgs (ts := []) vs () = some () := rfl

@[t_step_simp] theorem denoteArgs_cons {V : Ty → Type} (vs : List ((t : Ty) × V t))
    {t : Ty} {ts : List Ty} (a : Arg K t) (as : Tup (Arg K) ts) :
    denoteArgs (ts := t :: ts) vs (a, as) =
      match denoteArg vs a, denoteArgs vs as with
      | some a', some as' => some (a', as')
      | _, _ => none := rfl

@[t_step_simp] theorem lookupL_zero {L : List Ty → Type} {ts : List Ty} (l : L ts)
    (ls : List ((ts : List Ty) × L ts)) :
    lookupL (⟨ts, l⟩ :: ls) ts 0 = some l := by
  dsimp only [lookupL, listGet?]
  exact castListTy_self ts l

@[t_step_simp] theorem lookupL_succ {L : List Ty → Type} (p : (ts : List Ty) × L ts)
    (ls : List ((ts : List Ty) × L ts)) (ts : List Ty) (j : Nat) :
    lookupL (p :: ls) ts j.succ = lookupL ls ts j := rfl

@[t_step_simp] theorem wp_denote_let_op1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {t : Ty} (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va =>
        code.wp (va.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False := by
  dsimp only [denote, op1, denoteArgs]
  cases denoteArg vs a <;> rfl

@[t_step_simp] theorem wp_denote_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {t1 t2 : Ty} (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  dsimp only [denote, op2, denoteArgs]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

end LeanQbe.T.StepSimp
