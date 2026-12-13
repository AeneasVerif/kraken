module

public import LeanQbe.T.WP
public import LeanQbe.T.Flat
public import LeanQbe.T.StepSimpAttr

/-!
# `[t_step_simp]` Simp Attribute & Core Typed-IR Step Rules (`StepSimp`)

Registers the `t_step_simp` simp attribute shared across Kraken target backends and typed-IR pass
proofs, and populates core target-independent step-simplification rules for:
1. Operand evaluation (`Arg.val`, `vals`) and leaf-wise scalar/pair lifts (`lift1`, `lift2`,
   `lift3`, `liftCmp`, `blendV`).
2. PHOAS weakest-precondition steps (`wp`, `Closed`, `wpRo`, `ClosedRo`, `Op.wp`, `op1`/`op2`/
   `op3`, and `OpCode.wp` reductions across scalar, vector, and float opcodes).
3. First-order `TFlat` denotation & de Bruijn lookup steps (`castTy`, `castListTy`, `listGet?`,
   `pushTup`, `lookupV`, `lookupL`, `denoteArg`, `denoteArgs`, `denote`, `denoteB`, `wp (denote …)`,
   and `wpRo (denote …)`).
4. First-order `TFlat.wfCheck` / `TBlocks.wfCheck`, `checkArg` / `checkArgs`, `pushTypes`, and
   `TFlat.noHlt` / `TBlocks.noHlt` step equivalences.

Every rule's left-hand side is headed by a `LeanQbe.T` IR/WP/Flat symbol, remaining strictly
disjoint from Kraken machine-instruction (`Directive.interp` / `Instr.interp`) goals.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.StepSimp

/-! ## 1. Operand, tuple, and scalar `lift*` evaluation -/

attribute [t_step_simp] cast_eq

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

@[t_step_simp] theorem lift1_float (f : ∀ {n}, BitVec n → BitVec n) (g : Bool → Bool)
    (fm : Fmt) (a : BitVec fm.width) :
    lift1 f g (.float fm) a = f a := rfl
@[t_step_simp] theorem lift2_float (f : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool) (fm : Fmt) (a b : BitVec fm.width) :
    lift2 f g (.float fm) a b = f a b := rfl
@[t_step_simp] theorem lift3_float (f : ∀ {n}, BitVec n → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool → Bool) (fm : Fmt) (a b c : BitVec fm.width) :
    lift3 f g (.float fm) a b c = f a b c := rfl
@[t_step_simp] theorem liftCmp_float (f : ∀ {n}, BitVec n → BitVec n → Bool)
    (g : Bool → Bool → Bool) (fm : Fmt) (a b : BitVec fm.width) :
    liftCmp f g (.float fm) a b = f a b := rfl

@[t_step_simp] theorem lift1_pair (f : ∀ {n}, BitVec n → BitVec n) (g : Bool → Bool)
    (s u : Ty) (a : Val (.pair s u)) :
    lift1 f g (.pair s u) a = (lift1 f g s a.1, lift1 f g u a.2) := rfl
@[t_step_simp] theorem lift2_pair (f : ∀ {n}, BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool) (s u : Ty) (a b : Val (.pair s u)) :
    lift2 f g (.pair s u) a b = (lift2 f g s a.1 b.1, lift2 f g u a.2 b.2) := rfl
@[t_step_simp] theorem lift3_pair (f : ∀ {n}, BitVec n → BitVec n → BitVec n → BitVec n)
    (g : Bool → Bool → Bool → Bool) (s u : Ty) (a b c : Val (.pair s u)) :
    lift3 f g (.pair s u) a b c = (lift3 f g s a.1 b.1 c.1, lift3 f g u a.2 b.2 c.2) := rfl
@[t_step_simp] theorem liftCmp_pair (f : ∀ {n}, BitVec n → BitVec n → Bool)
    (g : Bool → Bool → Bool) (s u : Ty) (a b : Val (.pair s u)) :
    liftCmp f g (.pair s u) a b = (liftCmp f g s a.1 b.1, liftCmp f g u a.2 b.2) := rfl

@[t_step_simp] theorem blendV_bool (c a b : Bool) :
    blendV .bool c a b = if c then a else b := rfl
@[t_step_simp] theorem blendV_bits (n : Nat) (c : Bool) (a b : BitVec n) :
    blendV (.bits n) c a b = if c then a else b := rfl
@[t_step_simp] theorem blendV_float (fm : Fmt) (c : Bool) (a b : BitVec fm.width) :
    blendV (.float fm) c a b = if c then a else b := rfl
@[t_step_simp] theorem blendV_pair (s u : Ty) (c : Val (Ty.pair s u).mask)
    (a b : Val (.pair s u)) :
    blendV (.pair s u) c a b = (blendV s c.1 a.1 b.1, blendV u c.2 a.2 b.2) := rfl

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

@[t_step_simp] theorem op_wp_mk {as ts : List Ty} (c : OpCode as ts) (args : Tup (Arg Val) as)
    (post : Tup Val ts → Prop) :
    (Op.mk c args).wp post = c.wp (vals args) post := rfl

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

@[t_step_simp] theorem wp_fnAddr (sym : Sym) (k : Val i64 → Expr Val Cont rs) :
    wp Γ Q X (.fnAddr sym k) m = False := rfl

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

@[t_step_simp] theorem closed_nil :
    Closed Γ Q X (.nil : Blocks Val Cont rs []) () = True := rfl

@[t_step_simp] theorem closed_cons {ts : List Ty} {sig : List (List Ty)}
    (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m', wp Γ Q X (b xs) m' → Js.1 xs m') ∧ Closed Γ Q X bs Js.2) := rfl

end WpSteps

section WpRoSteps
variable {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

@[t_step_simp] theorem wpRo_let {ts : List Ty} (op : Op Val ts)
    (k : Tup Val ts → Expr Val Cont rs) :
    wpRo ro Γ Q X (.let_ op k) m = op.wp (fun r => wpRo ro Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wpRo_let_op1 {t : Ty} {ts : List Ty} (c : OpCode [t] ts) (a : Arg Val t)
    (k : Tup Val ts → Expr Val Cont rs) :
    wpRo ro Γ Q X (.let_ (op1 c a) k) m =
      c.wp (a.val, ()) (fun r => wpRo ro Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wpRo_let_op2 {t u : Ty} {ts : List Ty} (c : OpCode [t, u] ts)
    (a : Arg Val t) (b : Arg Val u) (k : Tup Val ts → Expr Val Cont rs) :
    wpRo ro Γ Q X (.let_ (op2 c a b) k) m =
      c.wp (a.val, b.val, ()) (fun r => wpRo ro Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wpRo_let_op3 {t u w : Ty} {ts : List Ty} (c : OpCode [t, u, w] ts)
    (a : Arg Val t) (b : Arg Val u) (d : Arg Val w) (k : Tup Val ts → Expr Val Cont rs) :
    wpRo ro Γ Q X (.let_ (op3 c a b d) k) m =
      c.wp (a.val, b.val, d.val, ()) (fun r => wpRo ro Γ Q X (k r) m) := rfl

@[t_step_simp] theorem wpRo_roAddr (sym : Sym) (k : Val i64 → Expr Val Cont rs) :
    wpRo ro Γ Q X (.roAddr sym k) m =
      (∃ p, ro.addr sym = some p ∧ wpRo ro Γ Q X (k p) m) := rfl

@[t_step_simp] theorem wpRo_fnAddr (sym : Sym) (k : Val i64 → Expr Val Cont rs) :
    wpRo ro Γ Q X (.fnAddr sym k) m = False := rfl

@[t_step_simp] theorem wpRo_load (t : Ty) (a : Arg Val i64) (k : Val t → Expr Val Cont rs) :
    wpRo ro Γ Q X (.load t a k) m =
      (∃ v, loadVal (roLoadMem ro.mem m) t a.val = some v ∧ wpRo ro Γ Q X (k v) m) := rfl

@[t_step_simp] theorem wpRo_store {t : Ty} (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val Cont rs) :
    wpRo ro Γ Q X (.store v a k) m =
      (storeOk m t a.val ∧ wpRo ro Γ Q X k (storeMem m t a.val v.val)) := rfl

@[t_step_simp] theorem wpRo_jnz (c : Arg Val .bool) (t e : Expr Val Cont rs) :
    wpRo ro Γ Q X (.jnz c t e) m =
      ((c.val = true → wpRo ro Γ Q X t m) ∧ (c.val = false → wpRo ro Γ Q X e m)) := rfl

@[t_step_simp] theorem wpRo_jump {ts : List Ty} (j : Cont ts) (args : Tup (Arg Val) ts) :
    wpRo ro Γ Q X (.jump j args) m = j (vals args) m := rfl

@[t_step_simp] theorem wpRo_ret (vs : Tup (Arg Val) rs) :
    wpRo ro Γ Q X (.ret vs) m = Q (vals vs) m := rfl

@[t_step_simp] theorem wpRo_exit (f : Sym) {as : List Ty} (args : Tup (Arg Val) as) :
    wpRo ro Γ Q X (.exit f args) m = X f as (vals args) m := rfl

@[t_step_simp] theorem wpRo_hlt : wpRo ro Γ Q X (.hlt : Expr Val Cont rs) m = False := rfl

@[t_step_simp] theorem closedRo_nil :
    ClosedRo ro Γ Q X (.nil : Blocks Val Cont rs []) () = True := rfl

@[t_step_simp] theorem closedRo_cons {ts : List Ty} {sig : List (List Ty)}
    (b : Tup Val ts → Expr Val Cont rs) (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    ClosedRo ro Γ Q X (.cons b bs) Js =
      ((∀ xs m', wpRo ro Γ Q X (b xs) m' → Js.1 xs m') ∧ ClosedRo ro Γ Q X bs Js.2) := rfl

end WpRoSteps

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

@[t_step_simp] theorem opc_blend (t : Ty) {m : Ty} (h : m = t.mask)
    (args : Tup Val [m, t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.blend t m h) args post =
      post (blendV t (cast (congrArg Val h) args.1) args.2.1 args.2.2.1, ()) := by
  subst h; rfl

@[t_step_simp] theorem opc_bitcast (t u : Ty) (h : t.size = u.size)
    (args : Tup Val [t]) (post : Tup Val [u] → Prop) :
    OpCode.wp (.bitcast t u h) args post = post (ofBits u ((toBits t args.1).cast h), ()) := rfl

@[t_step_simp] theorem opc_shufd (t : Ty) (imm : BitVec 8) (args : Tup Val [t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.shufd t imm) args post =
      post (if simd128Ok t then ofBits t (shuffleDwords (toBits t args.1) imm) else args.1, ()) :=
  rfl

@[t_step_simp] theorem opc_shufb (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.shufb t) args post =
      post (if simd128Ok t then ofBits t (shuffleBytes (toBits t args.1) (toBits t args.2.1))
        else args.1, ()) := rfl

@[t_step_simp] theorem opc_alignr (t : Ty) (imm : BitVec 8) (args : Tup Val [t, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.alignr t imm) args post =
      post (if simd128Ok t then ofBits t (alignBytes (toBits t args.1) (toBits t args.2.1) imm)
        else args.1, ()) := rfl

@[t_step_simp] theorem opc_blendw (t : Ty) (imm : BitVec 8) (args : Tup Val [t, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.blendw t imm) args post =
      post (if simd128Ok t then ofBits t (blendWords (toBits t args.1) (toBits t args.2.1) imm)
        else args.1, ()) := rfl

@[t_step_simp] theorem opc_sha256rnds2 (args : Tup Val [v4i32, v4i32, v4i32])
    (post : Tup Val [v4i32] → Prop) :
    OpCode.wp .sha256rnds2 args post =
      post (ofBits v4i32
        (Sha256.rounds2 (toBits v4i32 args.1) (toBits v4i32 args.2.1) (toBits v4i32 args.2.2.1)),
        ()) := rfl

@[t_step_simp] theorem opc_sha256msg1 (args : Tup Val [v4i32, v4i32])
    (post : Tup Val [v4i32] → Prop) :
    OpCode.wp .sha256msg1 args post =
      post (ofBits v4i32 (Sha256.msg1 (toBits v4i32 args.1) (toBits v4i32 args.2.1)), ()) := rfl

@[t_step_simp] theorem opc_sha256msg2 (args : Tup Val [v4i32, v4i32])
    (post : Tup Val [v4i32] → Prop) :
    OpCode.wp .sha256msg2 args post =
      post (ofBits v4i32 (Sha256.msg2 (toBits v4i32 args.1) (toBits v4i32 args.2.1)), ()) := rfl

@[t_step_simp] theorem opc_pcmpMask (o : CmpOp) (t : Ty) (args : Tup Val [t, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.pcmpMask o t) args post = post (evalPcmpMask o t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_vmovemask (t : Ty) (args : Tup Val [t])
    (post : Tup Val [i64] → Prop) :
    OpCode.wp (.vmovemask t) args post = post (evalVmovemask t args.1, ()) := rfl

@[t_step_simp] theorem opc_splat (s v : Ty) (args : Tup Val [s]) (post : Tup Val [v] → Prop) :
    OpCode.wp (.splat s v) args post = post (evalSplat s v args.1, ()) := rfl

@[t_step_simp] theorem opc_insertLane (v e : Ty) (i : Nat) (args : Tup Val [v, e])
    (post : Tup Val [v] → Prop) :
    OpCode.wp (.insertLane v e i) args post =
      post (evalInsertLane v e i args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_extractLane (v e : Ty) (i : Nat) (args : Tup Val [v])
    (post : Tup Val [e] → Prop) :
    OpCode.wp (.extractLane v e i) args post = post (evalExtractLane v e i args.1, ()) := rfl

@[t_step_simp] theorem opc_perm128 (t : Ty) (imm : BitVec 8) (args : Tup Val [t, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.perm128 t imm) args post =
      post (evalPerm128 t imm args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_permd (idxTy t : Ty) (args : Tup Val [idxTy, t])
    (post : Tup Val [t] → Prop) :
    OpCode.wp (.permd idxTy t) args post = post (evalPermd idxTy t args.1 args.2.1, ()) := rfl

@[t_step_simp] theorem opc_fadd (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fadd t) args post =
      liftFloatRel2 Float.Model.UnpackedFloat.add t args.1 args.2.1 (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_fsub (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fsub t) args post =
      liftFloatRel2 Float.Model.UnpackedFloat.sub t args.1 args.2.1 (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_fmul (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fmul t) args post =
      liftFloatRel2 Float.Model.UnpackedFloat.mul t args.1 args.2.1 (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_fdiv (t : Ty) (args : Tup Val [t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fdiv t) args post =
      liftFloatRel2 Float.Model.UnpackedFloat.div t args.1 args.2.1 (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_ffma (t : Ty) (args : Tup Val [t, t, t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.ffma t) args post =
      liftFloatRel3 Float.Model.UnpackedFloat.fma t args.1 args.2.1 args.2.2.1
        (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_fsqrt (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fsqrt t) args post =
      liftFloatRel1 Float.Model.UnpackedFloat.sqrt t args.1 (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_fneg (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fneg t) args post =
      post (liftFloatUnary (fun {n} x => x ^^^ (1#n <<< (n - 1))) t args.1, ()) := rfl

@[t_step_simp] theorem opc_fabs (t : Ty) (args : Tup Val [t]) (post : Tup Val [t] → Prop) :
    OpCode.wp (.fabs t) args post =
      post (liftFloatUnary (fun {n} x => x &&& ~~~(1#n <<< (n - 1))) t args.1, ()) := rfl

@[t_step_simp] theorem opc_fcmp (o : FCmpOp) (t : Ty) {m : Ty} (h : m = t.mask)
    (args : Tup Val [t, t]) (post : Tup Val [m] → Prop) :
    OpCode.wp (.fcmp o t m h) args post =
      post (cast (congrArg (fun u => Tup Val [u]) h.symm)
        (liftFCmp o t args.1 args.2.1, ())) := by
  subst h; rfl

@[t_step_simp] theorem opc_uitofp (n : Nat) (f : Fmt) (args : Tup Val [.bits n])
    (post : Tup Val [.float f] → Prop) :
    OpCode.wp (.uitofp n f) args post =
      post (packFloat f (Float.Model.UnpackedFloat.ofInt f.format args.1.toNat), ()) := rfl

@[t_step_simp] theorem opc_sitofp (n : Nat) (f : Fmt) (args : Tup Val [.bits n])
    (post : Tup Val [.float f] → Prop) :
    OpCode.wp (.sitofp n f) args post =
      post (packFloat f (Float.Model.UnpackedFloat.ofInt f.format args.1.toInt), ()) := rfl

@[t_step_simp] theorem opc_fcvt (f g : Fmt) (args : Tup Val [.float f])
    (post : Tup Val [.float g] → Prop) :
    OpCode.wp (.fcvt f g) args post = convertFloat f g args.1 (fun r => post (r, ())) := rfl

@[t_step_simp] theorem opc_vfcvt (s d : Ty) (args : Tup Val [s])
    (post : Tup Val [d] → Prop) :
    OpCode.wp (.vfcvt s d) args post = convertFloatTree s d args.1 (fun r => post (r, ())) := rfl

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

@[t_step_simp ↓] theorem wp_denote_let_op1 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {t : Ty} (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va =>
        code.wp (va.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False := by
  dsimp only [denote, op1, denoteArgs]
  cases denoteArg vs a <;> rfl

@[t_step_simp ↓] theorem wp_denote_let_op2 {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    {t1 t2 : Ty} (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs)
    (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts)) (m : Mem 64) :
    wp Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs => wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  dsimp only [denote, op2, denoteArgs]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

@[t_step_simp] theorem listGet?_nil {α : Type} (i : Nat) :
    listGet? ([] : List α) i = none := rfl

@[t_step_simp] theorem listGet?_cons_zero {α : Type} (x : α) (xs : List α) :
    listGet? (x :: xs) 0 = some x := rfl

@[t_step_simp] theorem listGet?_cons_succ {α : Type} (x : α) (xs : List α) (i : Nat) :
    listGet? (x :: xs) i.succ = listGet? xs i := rfl

@[t_step_simp] theorem lookupV_zero {V : Ty → Type} {t : Ty} (v : V t)
    (vs : List ((u : Ty) × V u)) :
    lookupV (⟨t, v⟩ :: vs) t 0 = some v := by
  dsimp only [lookupV, listGet?]
  exact castTy_self t v

@[t_step_simp] theorem lookupV_succ {V : Ty → Type} (p : (u : Ty) × V u)
    (vs : List ((u : Ty) × V u)) (t : Ty) (i : Nat) :
    lookupV (p :: vs) t i.succ = lookupV vs t i := rfl

@[t_step_simp] theorem idxArg_imm (nv : Nat) {t : Ty} (c : Val t) :
    idxArg nv (.imm c : Arg K t) = .imm c := rfl

@[t_step_simp] theorem idxArgs_nil (nv : Nat) :
    idxArgs nv (ts := []) () = () := rfl

@[t_step_simp] theorem idxArgs_cons (nv : Nat) {t : Ty} {ts : List Ty}
    (a : Arg K t) (as : Tup (Arg K) ts) :
    idxArgs nv (ts := t :: ts) (a, as) = (idxArg nv a, idxArgs nv as) := rfl

@[t_step_simp] theorem tupLevels_nil {α : Type} (n : Nat) :
    Tup.levels ([] : List α) n = () := rfl

@[t_step_simp] theorem tupLevels_cons {α : Type} (a : α) (as : List α) (n : Nat) :
    Tup.levels (a :: as) n = (n, Tup.levels as (n + 1)) := rfl

section DenoteSteps
variable {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
  {vs : List ((t : Ty) × V t)} {ls : List ((ts : List Ty) × L ts)}

@[t_step_simp] theorem denote_let {ts : List Ty} (op : Op K ts) (k : TFlat rs) :
    denote V L (.let_ op k) vs ls =
      match denoteArgs vs op.args with
      | some args' => .let_ ⟨op.code, args'⟩ fun xs => denote V L k (pushTup xs vs) ls
      | none => .hlt := rfl

@[t_step_simp] theorem denote_roAddr (sym : Sym) (k : TFlat rs) :
    denote V L (.roAddr sym k) vs ls =
      .roAddr sym fun p => denote V L k (⟨i64, p⟩ :: vs) ls := rfl

@[t_step_simp] theorem denote_fnAddr (sym : Sym) (k : TFlat rs) :
    denote V L (.fnAddr sym k) vs ls =
      .fnAddr sym fun p => denote V L k (⟨i64, p⟩ :: vs) ls := rfl

@[t_step_simp] theorem denote_load (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    denote V L (.load t a k) vs ls =
      match denoteArg vs a with
      | some a' => .load t a' fun v => denote V L k (⟨t, v⟩ :: vs) ls
      | none => .hlt := rfl

@[t_step_simp] theorem denote_store {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    denote V L (.store v a k) vs ls =
      match denoteArg vs v, denoteArg vs a with
      | some v', some a' => .store v' a' (denote V L k vs ls)
      | _, _ => .hlt := rfl

@[t_step_simp] theorem denote_call {as : List Ty} {hint : InlineHint} (f : Sym) (bs : List Ty)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    denote V L (.call f bs (hint := hint) args k) vs ls =
      match denoteArgs vs args with
      | some args' =>
        .call f (bs := bs) (hint := hint) args' fun xs => denote V L k (pushTup xs vs) ls
      | none => .hlt := rfl

@[t_step_simp] theorem denote_callTable {as : List Ty} (tbl : CallTable) (bs : List Ty)
    (idx : Arg K i32) (args : Tup (Arg K) as) (k : TFlat rs) :
    denote V L (.callTable tbl bs idx args k) vs ls =
      match denoteArg vs idx, denoteArgs vs args with
      | some idx', some args' =>
        .callTable tbl (bs := bs) idx' args' fun xs => denote V L k (pushTup xs vs) ls
      | _, _ => .hlt := rfl

@[t_step_simp] theorem denote_callInd {as : List Ty} (fn : Arg K i64) (bs : List Ty)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    denote V L (.callInd fn bs args k) vs ls =
      match denoteArg vs fn, denoteArgs vs args with
      | some fn', some args' =>
        .callInd fn' (bs := bs) args' fun xs => denote V L k (pushTup xs vs) ls
      | _, _ => .hlt := rfl

@[t_step_simp] theorem denote_stackalloc (size align : Nat) (ts : List Ty) (body k : TFlat rs) :
    denote V L (.stackalloc size align ts body k) vs ls =
      .stackalloc size align (ts := ts)
        (fun p d => denote V L body (⟨i64, p⟩ :: vs) [⟨ts, d⟩])
        (fun xs => denote V L k (pushTup xs vs) ls) := rfl

@[t_step_simp] theorem denote_jnz (c : Arg K .bool) (t e : TFlat rs) :
    denote V L (.jnz c t e) vs ls =
      match denoteArg vs c with
      | some c' => .jnz c' (denote V L t vs ls) (denote V L e vs ls)
      | none => .hlt := rfl

@[t_step_simp] theorem denote_jump {ts : List Ty} (j : Nat) (args : Tup (Arg K) ts) :
    denote V L (.jump (rs := rs) j args) vs ls =
      match lookupL ls ts j, denoteArgs vs args with
      | some j', some args' => .jump j' args'
      | _, _ => .hlt := rfl

@[t_step_simp] theorem denote_ret (vsA : Tup (Arg K) rs) :
    denote V L (.ret vsA) vs ls =
      match denoteArgs vs vsA with
      | some vs' => .ret vs'
      | none => .hlt := rfl

@[t_step_simp] theorem denote_exit {as : List Ty} (f : Sym) (args : Tup (Arg K) as) :
    denote V L (.exit (rs := rs) f args) vs ls =
      match denoteArgs vs args with
      | some args' => .exit f args'
      | none => .hlt := rfl

@[t_step_simp] theorem denote_hlt :
    denote V L (.hlt : TFlat rs) vs ls = .hlt := rfl

@[t_step_simp] theorem denote_group {sig : List (List Ty)} (bs : TBlocks rs sig) (k : TFlat rs) :
    denote V L (.group bs k) vs ls =
      .group (fun Js => denoteB V L bs vs (pushTup Js ls))
        (fun Js => denote V L k vs (pushTup Js ls)) := rfl

@[t_step_simp] theorem denoteB_nil :
    denoteB V L (.nil : TBlocks rs []) vs ls = .nil := rfl

@[t_step_simp] theorem denoteB_cons {ts : List Ty} {sig : List (List Ty)}
    (b : TFlat rs) (bs : TBlocks rs sig) :
    denoteB V L (.cons (ts := ts) b bs) vs ls =
      .cons (fun xs => denote V L b (pushTup xs vs) ls) (denoteB V L bs vs ls) := rfl

end DenoteSteps

section WpDenoteSteps
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
  {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}

@[t_step_simp ↓] theorem wp_denote_let_op3 {ts : List Ty} {t1 t2 t3 : Ty}
    (code : OpCode [t1, t2, t3] ts) (a : Arg K t1) (b : Arg K t2) (c : Arg K t3) (k : TFlat rs) :
    wp Γ Q X (denote Val Cont (.let_ (op3 code a b c) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b, denoteArg vs c with
      | some va, some vb, some vc =>
        code.wp (va.val, vb.val, vc.val, ()) fun xs =>
          wp Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _, _ => False := by
  dsimp only [denote, op3, denoteArgs]
  cases denoteArg vs a <;> cases denoteArg vs b <;> cases denoteArg vs c <;> rfl

@[t_step_simp ↓] theorem wp_denote_roAddr (sym : Sym) (k : TFlat rs) :
    wp Γ Q X (denote Val Cont (.roAddr sym k) vs ls) m = False := rfl

@[t_step_simp ↓] theorem wp_denote_fnAddr (sym : Sym) (k : TFlat rs) :
    wp Γ Q X (denote Val Cont (.fnAddr sym k) vs ls) m = False := rfl

@[t_step_simp ↓] theorem wp_denote_load (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    wp Γ Q X (denote Val Cont (.load t a k) vs ls) m =
      match denoteArg vs a with
      | some va =>
        ∃ v, loadVal m t va.val = some v ∧ wp Γ Q X (denote Val Cont k (⟨t, v⟩ :: vs) ls) m
      | none => False := by
  dsimp only [denote]
  cases denoteArg vs a <;> rfl

@[t_step_simp ↓] theorem wp_denote_store {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    wp Γ Q X (denote Val Cont (.store v a k) vs ls) m =
      match denoteArg vs v, denoteArg vs a with
      | some vv, some va =>
        storeOk m t va.val ∧ wp Γ Q X (denote Val Cont k vs ls) (storeMem m t va.val vv.val)
      | _, _ => False := by
  dsimp only [denote]
  cases denoteArg vs v <;> cases denoteArg vs a <;> rfl

@[t_step_simp ↓] theorem wp_denote_jnz (c : Arg K .bool) (t e : TFlat rs) :
    wp Γ Q X (denote Val Cont (.jnz c t e) vs ls) m =
      match denoteArg vs c with
      | some vc =>
        (vc.val = true → wp Γ Q X (denote Val Cont t vs ls) m) ∧
        (vc.val = false → wp Γ Q X (denote Val Cont e vs ls) m)
      | none => False := by
  dsimp only [denote]
  cases denoteArg vs c <;> rfl

@[t_step_simp ↓] theorem wp_denote_jump {ts : List Ty} (j : Nat) (args : Tup (Arg K) ts) :
    wp Γ Q X (denote Val Cont (.jump (rs := rs) j args) vs ls) m =
      match lookupL ls ts j, denoteArgs vs args with
      | some j', some args' => j' (vals args') m
      | _, _ => False := by
  dsimp only [denote]
  cases lookupL ls ts j <;> cases denoteArgs vs args <;> rfl

@[t_step_simp ↓] theorem wp_denote_ret (vsA : Tup (Arg K) rs) :
    wp Γ Q X (denote Val Cont (.ret vsA) vs ls) m =
      match denoteArgs vs vsA with
      | some vs' => Q (vals vs') m
      | none => False := by
  dsimp only [denote]
  cases denoteArgs vs vsA <;> rfl

@[t_step_simp ↓] theorem wp_denote_exit {as : List Ty} (f : Sym) (args : Tup (Arg K) as) :
    wp Γ Q X (denote Val Cont (.exit (rs := rs) f args) vs ls) m =
      match denoteArgs vs args with
      | some args' => X f as (vals args') m
      | none => False := by
  dsimp only [denote]
  cases denoteArgs vs args <;> rfl

@[t_step_simp ↓] theorem wp_denote_hlt :
    wp Γ Q X (denote Val Cont (.hlt : TFlat rs) vs ls) m = False := rfl

end WpDenoteSteps

section WpRoDenoteSteps
variable {ro : RoState} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
  {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}

@[t_step_simp ↓] theorem wpRo_denote_let_op1 {ts : List Ty} {t : Ty}
    (code : OpCode [t] ts) (a : Arg K t) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.let_ (op1 code a) k) vs ls) m =
      match denoteArg vs a with
      | some va =>
        code.wp (va.val, ()) fun xs => wpRo ro Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | none => False := by
  dsimp only [denote, op1, denoteArgs]
  cases denoteArg vs a <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_let_op2 {ts : List Ty} {t1 t2 : Ty}
    (code : OpCode [t1, t2] ts) (a : Arg K t1) (b : Arg K t2) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.let_ (op2 code a b) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b with
      | some va, some vb =>
        code.wp (va.val, vb.val, ()) fun xs =>
          wpRo ro Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _ => False := by
  dsimp only [denote, op2, denoteArgs]
  cases denoteArg vs a <;> cases denoteArg vs b <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_let_op3 {ts : List Ty} {t1 t2 t3 : Ty}
    (code : OpCode [t1, t2, t3] ts) (a : Arg K t1) (b : Arg K t2) (c : Arg K t3) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.let_ (op3 code a b c) k) vs ls) m =
      match denoteArg vs a, denoteArg vs b, denoteArg vs c with
      | some va, some vb, some vc =>
        code.wp (va.val, vb.val, vc.val, ()) fun xs =>
          wpRo ro Γ Q X (denote Val Cont k (pushTup xs vs) ls) m
      | _, _, _ => False := by
  dsimp only [denote, op3, denoteArgs]
  cases denoteArg vs a <;> cases denoteArg vs b <;> cases denoteArg vs c <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_roAddr (sym : Sym) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.roAddr sym k) vs ls) m =
      (∃ p, ro.addr sym = some p ∧ wpRo ro Γ Q X (denote Val Cont k (⟨i64, p⟩ :: vs) ls) m) := rfl

@[t_step_simp ↓] theorem wpRo_denote_fnAddr (sym : Sym) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.fnAddr sym k) vs ls) m = False := rfl

@[t_step_simp ↓] theorem wpRo_denote_load (t : Ty) (a : Arg K i64) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.load t a k) vs ls) m =
      match denoteArg vs a with
      | some va =>
        ∃ v, loadVal (roLoadMem ro.mem m) t va.val = some v ∧
          wpRo ro Γ Q X (denote Val Cont k (⟨t, v⟩ :: vs) ls) m
      | none => False := by
  dsimp only [denote]
  cases denoteArg vs a <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_store {t : Ty} (v : Arg K t) (a : Arg K i64) (k : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.store v a k) vs ls) m =
      match denoteArg vs v, denoteArg vs a with
      | some vv, some va =>
        storeOk m t va.val ∧
          wpRo ro Γ Q X (denote Val Cont k vs ls) (storeMem m t va.val vv.val)
      | _, _ => False := by
  dsimp only [denote]
  cases denoteArg vs v <;> cases denoteArg vs a <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_jnz (c : Arg K .bool) (t e : TFlat rs) :
    wpRo ro Γ Q X (denote Val Cont (.jnz c t e) vs ls) m =
      match denoteArg vs c with
      | some vc =>
        (vc.val = true → wpRo ro Γ Q X (denote Val Cont t vs ls) m) ∧
        (vc.val = false → wpRo ro Γ Q X (denote Val Cont e vs ls) m)
      | none => False := by
  dsimp only [denote]
  cases denoteArg vs c <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_jump {ts : List Ty} (j : Nat) (args : Tup (Arg K) ts) :
    wpRo ro Γ Q X (denote Val Cont (.jump (rs := rs) j args) vs ls) m =
      match lookupL ls ts j, denoteArgs vs args with
      | some j', some args' => j' (vals args') m
      | _, _ => False := by
  dsimp only [denote]
  cases lookupL ls ts j <;> cases denoteArgs vs args <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_ret (vsA : Tup (Arg K) rs) :
    wpRo ro Γ Q X (denote Val Cont (.ret vsA) vs ls) m =
      match denoteArgs vs vsA with
      | some vs' => Q (vals vs') m
      | none => False := by
  dsimp only [denote]
  cases denoteArgs vs vsA <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_exit {as : List Ty} (f : Sym) (args : Tup (Arg K) as) :
    wpRo ro Γ Q X (denote Val Cont (.exit (rs := rs) f args) vs ls) m =
      match denoteArgs vs args with
      | some args' => X f as (vals args') m
      | none => False := by
  dsimp only [denote]
  cases denoteArgs vs args <;> rfl

@[t_step_simp ↓] theorem wpRo_denote_hlt :
    wpRo ro Γ Q X (denote Val Cont (.hlt : TFlat rs) vs ls) m = False := rfl

end WpRoDenoteSteps

section WpRoIndDenoteSteps
variable {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty} {Q : Post rs} {X : XPost}
  {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} {m : Mem 64}

@[t_step_simp ↓] theorem wpRoInd_denote_fnAddr (sym : Sym) (k : TFlat rs) :
    wpRoInd ro Γ Ψ Q X (denote Val Cont (.fnAddr sym k) vs ls) m =
      (∃ p, ro.codeAddr sym = some p ∧
        wpRoInd ro Γ Ψ Q X (denote Val Cont k (⟨i64, p⟩ :: vs) ls) m) := rfl

@[t_step_simp ↓] theorem wpRoInd_denote_callInd {as : List Ty} (fn : Arg K i64) (bs : List Ty)
    (args : Tup (Arg K) as) (k : TFlat rs) :
    wpRoInd ro Γ Ψ Q X (denote Val Cont (.callInd fn bs args k) vs ls) m =
      match denoteArg vs fn, denoteArgs vs args with
      | some fn', some args' =>
        ∃ (P : Post bs) (E : XPost), Ψ fn'.val as bs (vals args') m P E ∧
          (∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (denote Val Cont k (pushTup r vs) ls) m') ∧
          (∀ g cs xs m', E g cs xs m' → X g cs xs m')
      | _, _ => False := by
  dsimp only [denote]
  cases denoteArg vs fn <;> cases denoteArgs vs args <;> rfl

end WpRoIndDenoteSteps

/-! ## 5. `TFlat.wfCheck`, `TBlocks.wfCheck`, `checkArg*`, `pushTypes`, and `noHlt` step rules -/

@[t_step_simp] theorem pushTypes_nil {α : Type} (acc : List α) :
    pushTypes [] acc = acc := rfl

@[t_step_simp] theorem pushTypes_cons {α : Type} (a : α) (as acc : List α) :
    pushTypes (a :: as) acc = pushTypes as (a :: acc) := rfl

@[t_step_simp] theorem checkArg_imm (Γ : List Ty) {t : Ty} (c : Val t) :
    checkArg Γ t (.imm c) = true := rfl

@[t_step_simp] theorem checkArg_var0 (Γ : List Ty) (t : Ty) :
    checkArg (t :: Γ) t (.var 0) = true := by
  dsimp only [checkArg, listGet?]
  cases tyDecEq t t with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

@[t_step_simp] theorem checkArg_var_succ (u : Ty) (Γ : List Ty) (t : Ty) (i : Nat) :
    checkArg (u :: Γ) t (.var i.succ) = checkArg Γ t (.var i) := rfl

@[t_step_simp] theorem checkArgs_nil (Γ : List Ty) :
    checkArgs Γ (ts := []) () = true := rfl

@[t_step_simp] theorem checkArgs_cons_eq_true (Γ : List Ty) {t : Ty} {ts : List Ty}
    (a : Arg K t) (as : Tup (Arg K) ts) :
    checkArgs Γ (ts := t :: ts) (a, as) = true ↔
      checkArg Γ t a = true ∧ checkArgs Γ as = true := by
  dsimp only [checkArgs]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem checkArgs_op1_eq_true (Γ : List Ty) {t : Ty} {ts : List Ty}
    (c : OpCode [t] ts) (a : Arg K t) :
    checkArgs Γ (op1 c a).args = true ↔ checkArg Γ t a = true := by
  dsimp only [op1, checkArgs]; rw [Bool.and_true]

@[t_step_simp] theorem checkArgs_op2_eq_true (Γ : List Ty) {t u : Ty} {ts : List Ty}
    (c : OpCode [t, u] ts) (a : Arg K t) (b : Arg K u) :
    checkArgs Γ (op2 c a b).args = true ↔
      checkArg Γ t a = true ∧ checkArg Γ u b = true := by
  dsimp only [op2, checkArgs]; rw [Bool.and_true, Bool.and_eq_true]

@[t_step_simp] theorem checkArgs_op3_eq_true (Γ : List Ty) {t u w : Ty} {ts : List Ty}
    (c : OpCode [t, u, w] ts) (a : Arg K t) (b : Arg K u) (d : Arg K w) :
    checkArgs Γ (op3 c a b d).args = true ↔
      checkArg Γ t a = true ∧ checkArg Γ u b = true ∧ checkArg Γ w d = true := by
  dsimp only [op3, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]

section WfCheckSteps
variable {rs : List Ty} {Γ : List Ty} {Δ : List (List Ty)}

@[t_step_simp] theorem wfCheck_let {ts : List Ty} {op : Op K ts} {k : TFlat rs} :
    (TFlat.let_ op k).wfCheck Γ Δ = true ↔
      checkArgs Γ op.args = true ∧ k.wfCheck (pushTypes ts Γ) Δ = true := by
  dsimp only [TFlat.wfCheck]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem wfCheck_let_op1 {t : Ty} {ts : List Ty}
    {c : OpCode [t] ts} {a : Arg K t} {k : TFlat rs} :
    (TFlat.let_ (op1 c a) k).wfCheck Γ Δ = true ↔
      checkArg Γ t a = true ∧ k.wfCheck (pushTypes ts Γ) Δ = true := by
  dsimp only [TFlat.wfCheck, op1, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]

@[t_step_simp] theorem wfCheck_let_op2 {t u : Ty} {ts : List Ty}
    {c : OpCode [t, u] ts} {a : Arg K t} {b : Arg K u} {k : TFlat rs} :
    (TFlat.let_ (op2 c a b) k).wfCheck Γ Δ = true ↔
      checkArg Γ t a = true ∧ checkArg Γ u b = true ∧
        k.wfCheck (pushTypes ts Γ) Δ = true := by
  dsimp only [TFlat.wfCheck, op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem wfCheck_let_op3 {t u w : Ty} {ts : List Ty}
    {c : OpCode [t, u, w] ts} {a : Arg K t} {b : Arg K u} {d : Arg K w} {k : TFlat rs} :
    (TFlat.let_ (op3 c a b d) k).wfCheck Γ Δ = true ↔
      checkArg Γ t a = true ∧ checkArg Γ u b = true ∧ checkArg Γ w d = true ∧
        k.wfCheck (pushTypes ts Γ) Δ = true := by
  dsimp only [TFlat.wfCheck, op3, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem wfCheck_roAddr {sym : Sym} {k : TFlat rs} :
    (TFlat.roAddr sym k).wfCheck Γ Δ = true ↔ k.wfCheck (i64 :: Γ) Δ = true := Iff.rfl

@[t_step_simp] theorem wfCheck_fnAddr {sym : Sym} {k : TFlat rs} :
    (TFlat.fnAddr sym k).wfCheck Γ Δ = true ↔ k.wfCheck (i64 :: Γ) Δ = true := Iff.rfl

@[t_step_simp] theorem wfCheck_load {t : Ty} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.load t a k).wfCheck Γ Δ = true ↔
      checkArg Γ i64 a = true ∧ k.wfCheck (t :: Γ) Δ = true := by
  dsimp only [TFlat.wfCheck]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem wfCheck_store {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.store v a k).wfCheck Γ Δ = true ↔
      checkArg Γ t v = true ∧ checkArg Γ i64 a = true ∧ k.wfCheck Γ Δ = true := by
  dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem wfCheck_call {as : List Ty} {hint : InlineHint}
    {f : Sym} {bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.call f bs (hint := hint) args k).wfCheck Γ Δ = true ↔
      checkArgs Γ args = true ∧ k.wfCheck (pushTypes bs Γ) Δ = true := by
  dsimp only [TFlat.wfCheck]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem wfCheck_callTable {as : List Ty} {tbl : CallTable} {bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callTable tbl bs idx args k).wfCheck Γ Δ = true ↔
      checkArg Γ i32 idx = true ∧ checkArgs Γ args = true ∧
        k.wfCheck (pushTypes bs Γ) Δ = true := by
  dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem wfCheck_callInd {as : List Ty} {fn : Arg K i64} {bs : List Ty}
    {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callInd fn bs args k).wfCheck Γ Δ = true ↔
      checkArg Γ i64 fn = true ∧ checkArgs Γ args = true ∧
        k.wfCheck (pushTypes bs Γ) Δ = true := by
  dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem wfCheck_stackalloc {size align : Nat} {ts : List Ty} {body k : TFlat rs} :
    (TFlat.stackalloc size align ts body k).wfCheck Γ Δ = true ↔
      body.wfCheck (i64 :: Γ) [ts] = true ∧ k.wfCheck (pushTypes ts Γ) Δ = true := by
  dsimp only [TFlat.wfCheck]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem wfCheck_jnz {c : Arg K .bool} {t e : TFlat rs} :
    (TFlat.jnz c t e).wfCheck Γ Δ = true ↔
      checkArg Γ .bool c = true ∧ t.wfCheck Γ Δ = true ∧ e.wfCheck Γ Δ = true := by
  dsimp only [TFlat.wfCheck]; simp only [Bool.and_eq_true, and_assoc]

@[t_step_simp] theorem wfCheck_jump {ts : List Ty} {j : Nat} {args : Tup (Arg K) ts} :
    (TFlat.jump (rs := rs) j args).wfCheck Γ Δ = true ↔
      listGet? Δ j = some ts ∧ checkArgs Γ args = true := by
  dsimp only [TFlat.wfCheck]
  rw [Bool.and_eq_true]
  refine and_congr_left fun _ => ?_
  cases h : listGet? Δ j with
  | none => simp
  | some ts' =>
    cases hdec : listTyDecEq ts' ts with
    | isFalse hne => simp [hdec]; exact hne
    | isTrue heq => subst heq; simp [hdec]

@[t_step_simp] theorem wfCheck_ret {vs : Tup (Arg K) rs} :
    (TFlat.ret vs).wfCheck Γ Δ = true ↔ checkArgs Γ vs = true := Iff.rfl

@[t_step_simp] theorem wfCheck_exit {as : List Ty} {f : Sym} {args : Tup (Arg K) as} :
    (TFlat.exit (rs := rs) f args).wfCheck Γ Δ = true ↔ checkArgs Γ args = true := Iff.rfl

@[t_step_simp] theorem wfCheck_hlt :
    (TFlat.hlt : TFlat rs).wfCheck Γ Δ = true := rfl

@[t_step_simp] theorem wfCheck_group {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs} :
    (TFlat.group bs k).wfCheck Γ Δ = true ↔
      bs.wfCheck Γ (pushTypes sig Δ) = true ∧ k.wfCheck Γ (pushTypes sig Δ) = true := by
  dsimp only [TFlat.wfCheck]; exact Bool.and_eq_true_iff

@[t_step_simp] theorem wfCheckB_nil :
    (TBlocks.nil : TBlocks rs []).wfCheck Γ Δ = true := rfl

@[t_step_simp] theorem wfCheckB_cons {ts : List Ty} {sig : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig} :
    (TBlocks.cons (ts := ts) b bs).wfCheck Γ Δ = true ↔
      b.wfCheck (pushTypes ts Γ) Δ = true ∧ bs.wfCheck Γ Δ = true := by
  dsimp only [TBlocks.wfCheck]; exact Bool.and_eq_true_iff

end WfCheckSteps

section NoHltSteps
variable {rs : List Ty}

@[t_step_simp] theorem noHlt_let {ts : List Ty} {op : Op K ts} {k : TFlat rs} :
    (TFlat.let_ op k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_roAddr {sym : Sym} {k : TFlat rs} :
    (TFlat.roAddr sym k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_fnAddr {sym : Sym} {k : TFlat rs} :
    (TFlat.fnAddr sym k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_load {t : Ty} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.load t a k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_store {t : Ty} {v : Arg K t} {a : Arg K i64} {k : TFlat rs} :
    (TFlat.store v a k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_call {as : List Ty} {hint : InlineHint}
    {f : Sym} {bs : List Ty} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.call f bs (hint := hint) args k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_callTable {as : List Ty} {tbl : CallTable} {bs : List Ty}
    {idx : Arg K i32} {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callTable tbl bs idx args k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_callInd {as : List Ty} {fn : Arg K i64} {bs : List Ty}
    {args : Tup (Arg K) as} {k : TFlat rs} :
    (TFlat.callInd fn bs args k).noHlt = k.noHlt := rfl
@[t_step_simp] theorem noHlt_stackalloc {size align : Nat} {ts : List Ty} {body k : TFlat rs} :
    (TFlat.stackalloc size align ts body k).noHlt = true ↔
      body.noHlt = true ∧ k.noHlt = true := by
  dsimp only [TFlat.noHlt]; exact Bool.and_eq_true_iff
@[t_step_simp] theorem noHlt_jnz {c : Arg K .bool} {t e : TFlat rs} :
    (TFlat.jnz c t e).noHlt = true ↔ t.noHlt = true ∧ e.noHlt = true := by
  dsimp only [TFlat.noHlt]; exact Bool.and_eq_true_iff
@[t_step_simp] theorem noHlt_jump {ts : List Ty} {j : Nat} {args : Tup (Arg K) ts} :
    (TFlat.jump (rs := rs) j args).noHlt = true := rfl
@[t_step_simp] theorem noHlt_ret {vs : Tup (Arg K) rs} :
    (TFlat.ret vs).noHlt = true := rfl
@[t_step_simp] theorem noHlt_exit {as : List Ty} {f : Sym} {args : Tup (Arg K) as} :
    (TFlat.exit (rs := rs) f args).noHlt = true := rfl
@[t_step_simp] theorem noHlt_hlt :
    (TFlat.hlt : TFlat rs).noHlt = false := rfl
@[t_step_simp] theorem noHlt_group {sig : List (List Ty)} {bs : TBlocks rs sig} {k : TFlat rs} :
    (TFlat.group bs k).noHlt = true ↔ bs.noHlt = true ∧ k.noHlt = true := by
  dsimp only [TFlat.noHlt]; exact Bool.and_eq_true_iff
@[t_step_simp] theorem noHltB_nil :
    (TBlocks.nil : TBlocks rs []).noHlt = true := rfl
@[t_step_simp] theorem noHltB_cons {ts : List Ty} {sig : List (List Ty)}
    {b : TFlat rs} {bs : TBlocks rs sig} :
    (TBlocks.cons (ts := ts) b bs).noHlt = true ↔ b.noHlt = true ∧ bs.noHlt = true := by
  dsimp only [TBlocks.noHlt]; exact Bool.and_eq_true_iff

end NoHltSteps

end LeanQbe.T.StepSimp
