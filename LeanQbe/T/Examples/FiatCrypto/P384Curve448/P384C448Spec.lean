module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatKSpec
public import LeanQbe.T.Examples.FiatCrypto.Core.LowerKSpec
public import LeanQbe.T.Examples.FiatCrypto.Secp256k1.Fe52Spec
public import LeanQbe.T.Examples.FiatCrypto.WideMath.P384Curve448Math
public import LeanQbe.T.Examples.FiatCrypto.P384Curve448.P384C448
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Arith

/-!
# Functional Correctness, Aliasing, `ModuleOk`, & DOIT CT for P-384 & Curve448 (`P384C448Spec`)

Proves end-to-end `<= std3` verification for all six wide-limb kernels
(`p384_{mul,add,sub}` over `Sat.SatK` and `c448_{mul,add,sub}` over `Core.LowerK`):
1. Limb-exact refinement of `WideMath.P384Curve448Math.{p384,c448}_{mul,add,sub}` (including
   limb-for-limb identity of `c448_mul` with Karatsuba via `c448_mul_eq_solinas_mul`), canonical
   `< p384` / `< 2^57` output bounds, and modular congruence across all 4 binary pointer-aliasing
   layouts (`Spec.or` via `Kit.binAllLayoutsSpec`).
2. Parametric `Func.Wf` and closed `p384C448_moduleOk : ModuleOk p384C448Env p384C448Module`.
3. Static `fnIsDoitSafe = true` (`by t_kernel_rfl`) and semantic `Func.IsCT` (`ObsSem.ct`)
   constant-time contracts for all six kernels.
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P384Curve448

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat
open LeanQbe.T.Examples.FiatCrypto.Core
open LeanQbe.T.Examples.FiatCrypto.Secp256k1
open LeanQbe.T.Examples.FiatCrypto.WideMath

@[expose] public section

/-! ## 1. Specifications, Environment, & Constant-Time Leakage Models -/

/-- Postcondition relation for `p384_mul`: limb-exact with `P384Curve448Math.p384_mul`, canonical
`< p384`, and Montgomery congruence `R384 * out ≡ a * b (mod p384)`. -/
def p384MulRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P384Curve448Math.p384_mul (bvVals as) (bvVals bs) ∧
  (P384Curve448Math.R384 * limbsVal rs) % P384Curve448Math.p384 =
    (limbsVal as * limbsVal bs) % P384Curve448Math.p384 ∧
  limbsVal rs < P384Curve448Math.p384

/-- Postcondition for `p384_add`: limb-exact, canonical `< p384`, exact `(a + b) % p384`. -/
def p384AddRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P384Curve448Math.p384_add (bvVals as) (bvVals bs) ∧
  limbsVal rs = (limbsVal as + limbsVal bs) % P384Curve448Math.p384 ∧
  limbsVal rs < P384Curve448Math.p384

/-- Postcondition for `p384_sub`: limb-exact, canonical `< p384`, exact `(a - b) mod p384`. -/
def p384SubRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P384Curve448Math.p384_sub (bvVals as) (bvVals bs) ∧
  (limbsVal rs : Int) =
    ((limbsVal as : Int) - (limbsVal bs : Int)) % (P384Curve448Math.p384 : Int) ∧
  limbsVal rs < P384Curve448Math.p384

/-- Input predicate for Curve448 `8×56` kernels: every limb `< 2^57`. -/
def C448BoundBV (xs : List (BitVec 64)) : Prop :=
  P384Curve448Math.LimbsBound 8 (2 ^ 57) (bvVals xs)

/-- Little-endian `56`-bit evaluation of a `List (BitVec 64)`. -/
def c448EvalBV (xs : List (BitVec 64)) : Nat :=
  P384Curve448Math.eval56 (bvVals xs)

/-- Postcondition relation for `c448_mul`: limb-exact with both Karatsuba `c448_mul` and Solinas
`c448_solinas_mul`, `< 2^57` per limb, and modular congruence mod `p448`. -/
def c448MulRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P384Curve448Math.c448_mul (bvVals as) (bvVals bs) ∧
  C448BoundBV rs ∧
  c448EvalBV rs % P384Curve448Math.p448 = (c448EvalBV as * c448EvalBV bs) % P384Curve448Math.p448

/-- Postcondition relation for `c448_add`: limb-exact, `< 2^57` per limb, mod `p448`. -/
def c448AddRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P384Curve448Math.c448_add (bvVals as) (bvVals bs) ∧
  C448BoundBV rs ∧
  c448EvalBV rs % P384Curve448Math.p448 = (c448EvalBV as + c448EvalBV bs) % P384Curve448Math.p448

/-- Postcondition relation for `c448_sub`: limb-exact, `< 2^57` per limb, mod `p448`. -/
def c448SubRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P384Curve448Math.c448_sub (bvVals as) (bvVals bs) ∧
  C448BoundBV rs ∧
  (c448EvalBV rs + c448EvalBV bs) % P384Curve448Math.p448 = c448EvalBV as % P384Curve448Math.p448 ∧
  (c448EvalBV rs : Int) % (P384Curve448Math.p448 : Int) =
    ((c448EvalBV as : Int) - (c448EvalBV bs : Int)) % (P384Curve448Math.p448 : Int)

/-- Four-layout `Spec.or` specification for `p384_mul`. -/
def p384MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 6
    (fun as bs => limbsVal as < P384Curve448Math.p384 ∧ limbsVal bs < P384Curve448Math.p384)
    p384MulRel

/-- Four-layout `Spec.or` specification for `p384_add`. -/
def p384AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 6
    (fun as bs => limbsVal as < P384Curve448Math.p384 ∧ limbsVal bs < P384Curve448Math.p384)
    p384AddRel

/-- Four-layout `Spec.or` specification for `p384_sub`. -/
def p384SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 6
    (fun as bs => limbsVal as < P384Curve448Math.p384 ∧ limbsVal bs < P384Curve448Math.p384)
    p384SubRel

/-- Four-layout `Spec.or` specification for `c448_mul`. -/
def c448MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 8 (fun as bs => C448BoundBV as ∧ C448BoundBV bs) c448MulRel

/-- Four-layout `Spec.or` specification for `c448_add`. -/
def c448AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 8 (fun as bs => C448BoundBV as ∧ C448BoundBV bs) c448AddRel

/-- Four-layout `Spec.or` specification for `c448_sub`. -/
def c448SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 8 (fun as bs => C448BoundBV as ∧ C448BoundBV bs) c448SubRel

/-- Contract environment for `p384C448Module`. -/
def p384C448Env : Env
  | "p384_mul", [.bits 64, .bits 64, .bits 64], [] => p384MulSpec
  | "p384_add", [.bits 64, .bits 64, .bits 64], [] => p384AddSpec
  | "p384_sub", [.bits 64, .bits 64, .bits 64], [] => p384SubSpec
  | "c448_mul", [.bits 64, .bits 64, .bits 64], [] => c448MulSpec
  | "c448_add", [.bits 64, .bits 64, .bits 64], [] => c448AddSpec
  | "c448_sub", [.bits 64, .bits 64, .bits 64], [] => c448SubSpec
  | _, _, _ => fun _ _ _ _ => False

/-- Public `n`-load leakage trace for `loadNKFrom p off n`. -/
def loadNLeak (p : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => []
  | off, n + 1 => .load i64 (p + BitVec.ofNat 64 (8 * off)) :: loadNLeak p (off + 1) n

/-- Public leakage trace for `p384_{mul,add,sub}` (`12` loads + `6` stores, `0` branches). -/
def p384BinLeak (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  loadNLeak pub.2.1 0 6 ++ loadNLeak pub.2.2 0 6 ++ storeArgsLeak pub.1 0 6

/-- Public leakage trace for `c448_{mul,add,sub}` (`LowerK` loads + `8` stores, `0` branches). -/
def c448BinLeak (es : List E) (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  (lowerListKLeak (c448BinIns (V := Val) pub.2.1 pub.2.2) (fun _ => false) false es []).1 ++
    storeArgsLeak pub.1 0 es.length

/-- Secret witness state for `p384_{mul,add,sub}` constant-time contracts. -/
structure P384BinSec where
  as : List (BitVec 64)
  bs : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Secret witness state for `c448_{mul,add,sub}` constant-time contracts. -/
structure C448BinSec where
  m : Mem 64

/-- Valid secret memory layout for `c448_{mul,add,sub}` constant-time contracts. -/
def C448BinCtValid (pub : BitVec 64 × BitVec 64 × BitVec 64) (sec : C448BinSec) : Prop :=
  (∀ i : Nat, i < 8 → ∃ v, loadVal sec.m i64 (pub.2.1 + BitVec.ofNat 64 (8 * i)) = some v) ∧
  (∀ i : Nat, i < 8 → ∃ v, loadVal sec.m i64 (pub.2.2 + BitVec.ofNat 64 (8 * i)) = some v) ∧
  ∃ old R, old.length = 8 ∧ (array64 pub.1 old ⋆ R) sec.m

end

/-! ## 2. P-384 `6×64` Pure Bridges & Register-Level WP Proofs -/

public section

private theorem evalSat_eq_wsEval : ∀ xs : List Nat,
    P384Curve448Math.evalSat xs = WS.eval WS.bound64 xs
  | [] => rfl
  | x :: xs => by
    change x + 2 ^ 64 * P384Curve448Math.evalSat xs = x + 2 ^ 64 * WS.eval WS.bound64 xs
    rw [evalSat_eq_wsEval xs]

private theorem evalSat_argVals (xs : List (Arg Val i64)) :
    P384Curve448Math.evalSat (argVals xs) = limbsArg xs := by
  rw [evalSat_eq_wsEval, eval_argVals]

private theorem evalSat_bvVals (xs : List (BitVec 64)) :
    P384Curve448Math.evalSat (bvVals xs) = limbsVal xs := by
  rw [evalSat_eq_wsEval, eval_bvVals]

private theorem p384Limbs64_argVals {n : Nat} {xs : List (Arg Val i64)} (h : xs.length = n) :
    P384Curve448Math.Limbs64 n (argVals xs) := by
  have hw := limbs64_argVals h; exact ⟨hw.1, hw.2⟩

private theorem p384Limbs64_bvVals {n : Nat} {xs : List (BitVec 64)} (h : xs.length = n) :
    P384Curve448Math.Limbs64 n (bvVals xs) := by
  have hw := limbs64_bvVals h; exact ⟨hw.1, hw.2⟩

private theorem argVals_map_var (xs : List (BitVec 64)) :
    argVals (xs.map Arg.var) = bvVals xs := by
  induction xs with
  | nil => rfl
  | cons x rest _ => simp [argVals, bvVals]

private theorem argVals_getD (xs : List (Arg Val i64)) (i : Nat) :
    (xs.getD i (.imm 0#64)).val.toNat = P384Curve448Math.limb (argVals xs) i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem pairVals_map_left (x : Arg Val i64) (ys : List (Arg Val i64)) :
    pairVals (ys.map (x, ·)) = (argVals ys).map (x.val.toNat, ·) := by
  induction ys with
  | nil => rfl
  | cons y rest _ => simp [pairVals, argVals]

private theorem p384Limbs6BV_argVals :
    argVals (p384Limbs6BV (V := Val)) = P384Curve448Math.p384Limbs := by decide

private theorem p384Limbs7BV_eval :
    limbsArg (p384Limbs7BV (V := Val)) = P384Curve448Math.p384 := by decide

private theorem macChain64_eq_productScan' :
    ∀ (acc ys : List Nat) (h c o x : Nat),
      acc.length = ys.length →
      P384Curve448Math.macChain64 h c o x acc ys =
        WS.productScan' WS.bound64 acc (ys.map (x, ·)) h c o
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, _, _, hl => by simp at hl
  | a :: acc, y :: ys, h, c, o, x, hl => by
    have ih := macChain64_eq_productScan' acc ys
      ((x * y) / 2 ^ 64) ((c + a + h) / 2 ^ 64)
      ((o + (c + a + h) % 2 ^ 64 + (x * y) % 2 ^ 64) / 2 ^ 64) x (Nat.succ.inj hl)
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    simp only [P384Curve448Math.macChain64, P384Curve448Math.mulSplit64,
      P384Curve448Math.addCarry64, WS.productScan', WS.tl_bound64, List.map_cons,
      List.headD, List.tail, hB]
    rw [ih]

private theorem addChain64_eq_wsAdd' :
    ∀ (cin : Nat) (as bs : List Nat),
      as.length = bs.length →
      P384Curve448Math.addChain64 cin as bs = WS.add' WS.bound64 cin as bs
  | _, [], [], _ => rfl
  | _, [], _ :: _, hl => by simp at hl
  | _, _ :: _, [], hl => by simp at hl
  | cin, a :: as, b :: bs, hl => by
    have ih := addChain64_eq_wsAdd' ((cin + a + b) / 2 ^ 64) as bs (Nat.succ.inj hl)
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    simp only [P384Curve448Math.addChain64, P384Curve448Math.addCarry64, WS.add', WS.tl_bound64,
      List.headD, List.tail, hB]
    rw [ih]

private theorem wsSubBorrow_eq_subChain64 :
    ∀ (bin : Bool) (as bs : List Nat),
      as.length = bs.length →
      let (ds, bw) := WS.subBorrow WS.bound64 bin as bs
      (ds, bw.toNat) = P384Curve448Math.subChain64 bin.toNat as bs
  | _, [], [], _ => rfl
  | _, [], _ :: _, hl => by simp at hl
  | _, _ :: _, [], hl => by simp at hl
  | bin, a :: as, b :: bs, hl => by
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    let bo := decide (a < b + bin.toNat)
    have ih := wsSubBorrow_eq_subChain64 bo as bs (Nat.succ.inj hl)
    rcases hsb : P384Curve448Math.subBorrow64 bin.toNat a b with ⟨d0, w0⟩
    have hstep : ((a + bo.toNat * 2 ^ 64) - (b + bin.toNat), bo.toNat) = (d0, w0) := by
      rw [← hsb]; dsimp only [bo, P384Curve448Math.subBorrow64]
      by_cases h : b + bin.toNat ≤ a <;>
        simp [h, show (a < b + bin.toNat) ↔ ¬ (b + bin.toNat ≤ a) by omega]
    obtain ⟨hd, hw⟩ := Prod.mk.inj hstep
    dsimp only at ih ⊢
    rcases hws : WS.subBorrow WS.bound64 bo as bs with ⟨ds, bout⟩
    rw [hws] at ih
    simp only [WS.subBorrow, WS.tl_bound64, List.headD, List.tail, hB,
      P384Curve448Math.subChain64, hsb]
    change (((a + bo.toNat * 2 ^ 64) - (b + bin.toNat)) :: (WS.subBorrow WS.bound64 bo as bs).1,
      (WS.subBorrow WS.bound64 bo as bs).2.toNat) = _
    rw [hws, hd, ← hw]
    dsimp only
    rw [← ih]

private theorem wsSelect'_eq_selectChain64 :
    ∀ (cond : Bool) (ts es : List Nat),
      ts.length = es.length →
      WS.select' cond ts es = P384Curve448Math.selectChain64 cond.toNat es ts
  | _, [], [], _ => rfl
  | _, [], _ :: _, hl => by simp at hl
  | _, _ :: _, [], hl => by simp at hl
  | cond, t :: ts, e :: es, hl => by
    have ih := wsSelect'_eq_selectChain64 cond ts es (Nat.succ.inj hl)
    cases cond <;>
      simp [WS.select', P384Curve448Math.selectChain64, P384Curve448Math.select64, ih]

private theorem p384Quot64K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (u0 : Arg Val i64) (k : Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ q, q.val.toNat = P384Curve448Math.p384Quot64 u0.val.toNat → wp Γ Q X (k q) m) :
    wp Γ Q X (p384Quot64K u0 k) m := by
  unfold p384Quot64K
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]
  refine hk (.var (u0.val + (u0.val <<< (32#64).toNat))) ?_
  change (u0.val + (u0.val <<< 32)).toNat =
    (u0.val.toNat + (u0.val.toNat % 2 ^ 32) * 2 ^ 32) % 2 ^ 64
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hsh : (u0.val.toNat <<< 32) % 2 ^ 64 = ((u0.val.toNat % 2 ^ 32) * 2 ^ 32) % 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hdiv : u0.val.toNat % 2 ^ 32 + 2 ^ 32 * (u0.val.toNat / 2 ^ 32) = u0.val.toNat :=
      Nat.mod_add_div u0.val.toNat (2 ^ 32)
    have hmul : u0.val.toNat * 2 ^ 32 =
        (u0.val.toNat % 2 ^ 32) * 2 ^ 32 + 2 ^ 64 * (u0.val.toNat / 2 ^ 32) := by
      have h32 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by rw [← Nat.pow_add]
      generalize u0.val.toNat % 2 ^ 32 = lo at hdiv ⊢
      generalize u0.val.toNat / 2 ^ 32 = hi at hdiv ⊢
      rw [← hdiv, ← h32]; generalize (2 : Nat) ^ 32 = H; grind
    rw [hmul, Nat.add_mul_mod_self_left]
  rw [Nat.add_mod, hsh, Nat.mod_mod, ← Nat.add_mod]

private theorem ofBool_add_nat (k1 k2 : Arg Val .bool) :
    (BitVec.ofNat 64 k1.val.toNat + BitVec.ofNat 64 k2.val.toNat).toNat =
      (P384Curve448Math.addCarry64 0 k1.val.toNat k2.val.toNat).1 := by
  dsimp only [P384Curve448Math.addCarry64]
  cases k1.val <;> cases k2.val <;> decide

private theorem p384AddMulLimbK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (acc : List (Arg Val i64)) (ai : Arg Val i64) (b : List (Arg Val i64))
    (hacc : acc.length = 7) (hb : b.length = 6)
    (k : List (Arg Val i64) → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ u u7,
      u.length = 7 →
      argVals u = (P384Curve448Math.p384AddMulLimb (argVals acc) ai.val.toNat (argVals b)).1 →
      u7.val.toNat = (P384Curve448Math.p384AddMulLimb (argVals acc) ai.val.toNat (argVals b)).2 →
      wp Γ Q X (k u u7) m) :
    wp Γ Q X (p384AddMulLimbK acc ai b k) m := by
  unfold p384AddMulLimbK
  refine productScanRawK_spec (acc.take 6) (b.map (ai, ·)) (.imm 0#64) (.imm false) (.imm false) _
    fun lo6 h' c' o' hloLen hraw => ?_
  refine addcOptK_spec (acc.getD 6 (.imm 0#64)) h' c' _ fun t1 k1 ⟨ht1, hk1, _⟩ => ?_
  refine addcOptK_spec t1 (.imm 0#64) o' _ fun v6 k2 ⟨hv6, hk2, _⟩ => ?_
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]
  have hmc : P384Curve448Math.macChain64 0 0 0 ai.val.toNat ((argVals acc).take 6)
      ((argVals b).take 6) = (argVals lo6, (h'.val.toNat, c'.val.toNat, o'.val.toNat)) := by
    have hb_take : (argVals b).take 6 = argVals b := List.take_of_length_le (by simp [hb])
    rw [hb_take, macChain64_eq_productScan' _ _ _ _ _ _ (by simp [hacc, hb]),
      ← argVals_take, ← pairVals_map_left]
    exact hraw
  have ha6 : (acc.getD 6 (.imm 0#64)).val.toNat = P384Curve448Math.limb (argVals acc) 6 :=
    argVals_getD acc 6
  have ht1_eq : P384Curve448Math.addCarry64 c'.val.toNat (P384Curve448Math.limb (argVals acc) 6)
      h'.val.toNat = (t1.val.toNat, k1.val.toNat) := by
    dsimp only [P384Curve448Math.addCarry64]
    rw [← ha6, ← ht1, ← hk1]
  have hv6_eq : P384Curve448Math.addCarry64 o'.val.toNat t1.val.toNat 0 =
      (v6.val.toNat, k2.val.toNat) := by
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    dsimp only [P384Curve448Math.addCarry64]
    rw [h0] at hv6 hk2; rw [← hv6, ← hk2]
  refine hk (lo6 ++ [v6]) (.var (BitVec.ofNat 64 k1.val.toNat + BitVec.ofNat 64 k2.val.toNat))
    (by simp [hloLen, hb]) ?_ ?_
  · unfold P384Curve448Math.p384AddMulLimb
    rw [hmc]; dsimp only; rw [ht1_eq]; dsimp only; rw [hv6_eq]; simp [argVals_append]
  · unfold P384Curve448Math.p384AddMulLimb
    rw [hmc]; dsimp only; rw [ht1_eq]; dsimp only; rw [hv6_eq]; dsimp only
    exact ofBool_add_nat k1 k2

private theorem p384MontStep7K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (u : List (Arg Val i64)) (hu : u.length = 7)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ step,
      step.length = 7 →
      argVals step = P384Curve448Math.p384MontStep7 (argVals u) →
      wp Γ Q X (k step) m) :
    wp Γ Q X (p384MontStep7K u k) m := by
  unfold p384MontStep7K
  refine p384Quot64K_spec (u.getD 0 (.imm 0#64)) _ fun q hq => ?_
  rw [argVals_getD u 0] at hq
  refine productScanRawK_spec (u.take 6) (p384Limbs6BV.map (q, ·))
    (.imm 0#64) (.imm false) (.imm false) _ fun lo6 h' c' o' hloLen hraw => ?_
  refine addcOptK_spec (u.getD 6 (.imm 0#64)) h' c' _ fun t1 k1 ⟨ht1, hk1, _⟩ => ?_
  refine addcOptK_spec t1 (.imm 0#64) o' _ fun r5 k2 ⟨hr5, hk2, _⟩ => ?_
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]
  have hmc : P384Curve448Math.macChain64 0 0 0 q.val.toNat ((argVals u).take 6)
      P384Curve448Math.p384Limbs = (argVals lo6, (h'.val.toNat, c'.val.toNat, o'.val.toNat)) := by
    rw [← p384Limbs6BV_argVals,
      macChain64_eq_productScan' _ _ _ _ _ _ (by simp [hu, p384Limbs6BV]),
      ← argVals_take, ← pairVals_map_left]
    exact hraw
  have hu6 : (u.getD 6 (.imm 0#64)).val.toNat = P384Curve448Math.limb (argVals u) 6 :=
    argVals_getD u 6
  have ht1_eq : P384Curve448Math.addCarry64 c'.val.toNat (P384Curve448Math.limb (argVals u) 6)
      h'.val.toNat = (t1.val.toNat, k1.val.toNat) := by
    dsimp only [P384Curve448Math.addCarry64]
    rw [← hu6, ← ht1, ← hk1]
  have hr5_eq : P384Curve448Math.addCarry64 o'.val.toNat t1.val.toNat 0 =
      (r5.val.toNat, k2.val.toNat) := by
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    dsimp only [P384Curve448Math.addCarry64]
    rw [h0] at hr5 hk2; rw [← hr5, ← hk2]
  have hlo6_len : lo6.length = 6 := by simpa [p384Limbs6BV] using hloLen
  refine hk (lo6.tail ++ [r5, .var (BitVec.ofNat 64 k1.val.toNat + BitVec.ofNat 64 k2.val.toNat)])
    (by simp [hlo6_len]) ?_
  unfold P384Curve448Math.p384MontStep7
  rw [← hq]; dsimp only; rw [hmc]; dsimp only; rw [ht1_eq]; dsimp only; rw [hr5_eq]; dsimp only
  rw [argVals_append, ← argVals_tail]
  simp only [argVals_cons, argVals_nil]
  congr 1; congr 1; congr 1; exact ofBool_add_nat k1 k2

private theorem p384WbwStep7K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (acc : List (Arg Val i64)) (ai : Arg Val i64) (b : List (Arg Val i64))
    (hacc : acc.length = 7) (hb : b.length = 6)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ acc',
      acc'.length = 7 →
      argVals acc' = P384Curve448Math.p384WbwStep7 (argVals acc) ai.val.toNat (argVals b) →
      wp Γ Q X (k acc') m) :
    wp Γ Q X (p384WbwStep7K acc ai b k) m := by
  unfold p384WbwStep7K
  refine p384AddMulLimbK_spec acc ai b hacc hb _ fun u u7 huLen huEq hu7Eq => ?_
  refine p384MontStep7K_spec u huLen _ fun step hsLen hsEq => ?_
  dsimp only [wp, Op.wp, OpCode.wp, vals, lift2]
  refine hk (step.take 6 ++ [.var ((step.getD 6 (.imm 0#64)).val + u7.val)])
    (by simp [hsLen]) ?_
  rcases hp : P384Curve448Math.p384AddMulLimb (argVals acc) ai.val.toNat (argVals b) with ⟨u0, u70⟩
  rw [hp] at huEq hu7Eq; dsimp only at huEq hu7Eq
  unfold P384Curve448Math.p384WbwStep7
  rw [hp]; dsimp only
  rw [← huEq, ← hu7Eq, ← hsEq, argVals_append, argVals_take]
  simp only [argVals_cons, argVals_nil]
  congr 1; congr 1
  dsimp only [P384Curve448Math.addCarry64]
  rw [← argVals_getD step 6, Nat.zero_add]
  exact BitVec.toNat_add _ _

private theorem p384WbwLoopK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (b : List (Arg Val i64)) (hb : b.length = 6) :
    ∀ (as acc : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val Cont rs),
      acc.length = 7 →
      (∀ out, out.length = 7 →
        argVals out = P384Curve448Math.p384WbwLoop (argVals acc) (argVals b) (argVals as) →
        wp Γ Q X (k out) m) →
      wp Γ Q X (p384WbwLoopK acc b as k) m
  | [], acc, k, hacc, hk => hk acc hacc rfl
  | ai :: rest, acc, k, hacc, hk => by
    unfold p384WbwLoopK
    refine p384WbwStep7K_spec acc ai b hacc hb _ fun acc' hacc' hstep => ?_
    refine p384WbwLoopK_spec b hb rest acc' k hacc' fun out hout hloop => ?_
    refine hk out hout ?_
    simpa [P384Curve448Math.p384WbwLoop, argVals_cons, hstep] using hloop

private theorem p384CondSub7_eq_condSubK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (u : List (Arg Val i64)) (hu : u.length = 7)
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ zs, zs.length = 6 →
      bvVals zs = P384Curve448Math.p384CondSub7 (argVals u) →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (condSubK 6 u p384Limbs7BV k) m := by
  refine condSubK_spec 6 u p384Limbs7BV (by omega) (by simp [p384Limbs7BV, hu]) k
    fun zs hzLen hzb => ?_
  refine hk zs hzLen ?_
  rw [hzb]
  have hp7 : argVals (p384Limbs7BV (V := Val)) = P384Curve448Math.p384Limbs ++ [0] := by decide
  have hu7 : (argVals u).length = 7 := by simp [hu]
  rcases hu_eq : argVals u with
    _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ | _⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp [hu_eq] at hu7)
  rw [hp7]
  unfold WS.condSub P384Curve448Math.p384CondSub7
  have hmax : max 7 (P384Curve448Math.p384Limbs ++ [0]).length = 7 := by decide
  simp only [List.length_cons, List.length_nil, hmax, Nat.sub_self, List.replicate_zero,
    List.append_nil, List.take_succ_cons, List.take_zero, P384Curve448Math.limb,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  have hsub7 := wsSubBorrow_eq_subChain64 false [u0, u1, u2, u3, u4, u5, u6]
    (P384Curve448Math.p384Limbs ++ [0]) (by simp [P384Curve448Math.p384Limbs])
  rcases hws : WS.subBorrow WS.bound64 false [u0, u1, u2, u3, u4, u5, u6]
    (P384Curve448Math.p384Limbs ++ [0]) with ⟨ds7, bw7⟩
  rw [hws] at hsub7; dsimp only [Bool.toNat_false] at hsub7 ⊢
  have hchain6 : P384Curve448Math.subChain64 0 [u0, u1, u2, u3, u4, u5, u6]
      (P384Curve448Math.p384Limbs ++ [0]) =
      let (d6, w5) := P384Curve448Math.subChain64 0 [u0, u1, u2, u3, u4, u5]
        P384Curve448Math.p384Limbs
      let (d6h, w6) := P384Curve448Math.subBorrow64 w5 u6 0
      (d6 ++ [d6h], w6) := by
    simp only [P384Curve448Math.p384Limbs, List.cons_append, List.nil_append,
      P384Curve448Math.subChain64]
  rw [hchain6] at hsub7
  rcases hsc : P384Curve448Math.subChain64 0 [u0, u1, u2, u3, u4, u5]
    P384Curve448Math.p384Limbs with ⟨d6, w5⟩
  rcases hsb6 : P384Curve448Math.subBorrow64 w5 u6 0 with ⟨d6h, w6⟩
  rw [hsc] at hsub7; dsimp only at hsub7
  rw [hsb6] at hsub7; dsimp only at hsub7 ⊢
  obtain ⟨hds7, hbw7⟩ := Prod.mk.inj hsub7
  have hd6_len : d6.length = 6 := by
    have := (P384Curve448Math.subChain64_spec (Nat.zero_le 1)
      (by
        have h7 : P384Curve448Math.Limbs64 7 (argVals u) := p384Limbs64_argVals hu
        rw [hu_eq] at h7
        exact P384Curve448Math.limbs64_take 6 h7 (by decide))
      P384Curve448Math.limbs64_p384Limbs).1.1
    dsimp only [List.take] at this
    rw [hsc] at this; exact this
  rw [hds7, ← hbw7]
  have hsel7 : (WS.select' bw7 [u0, u1, u2, u3, u4, u5, u6] (d6 ++ [d6h])).take 6 =
      WS.select' bw7 [u0, u1, u2, u3, u4, u5] d6 := by
    have h1 := WS.select'_correct bw7 [u0, u1, u2, u3, u4, u5, u6] (d6 ++ [d6h]) (by simp [hd6_len])
    have h2 := WS.select'_correct bw7 [u0, u1, u2, u3, u4, u5] d6 (by simp [hd6_len])
    rw [h1, h2]
    cases bw7
    · simp [List.take_append_of_le_length (Nat.le_of_eq hd6_len.symm),
        List.take_of_length_le (Nat.le_of_eq hd6_len)]
    · rfl
  rw [hsel7, wsSelect'_eq_selectChain64 bw7 [u0, u1, u2, u3, u4, u5] d6 (by simp [hd6_len])]

theorem p384MulCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (as bs : List (Arg Val i64)) (has : as.length = 6) (hbs : bs.length = 6)
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ zs, zs.length = 6 →
      bvVals zs = P384Curve448Math.p384_mul (argVals as) (argVals bs) →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (p384MulCoreK as bs k) m := by
  unfold p384MulCoreK
  refine p384WbwLoopK_spec bs hbs as (List.replicate 7 (.imm 0#64)) _ rfl
    fun acc7 hacc7 hloop => ?_
  refine p384CondSub7_eq_condSubK_spec acc7 hacc7 k fun zs hzLen hzEq => ?_
  refine hk zs hzLen ?_
  rw [hzEq, hloop]
  unfold P384Curve448Math.p384_mul
  have has6 : (argVals as).take 6 = argVals as := List.take_of_length_le (by simp [has])
  have hbs6 : (argVals bs).take 6 = argVals bs := List.take_of_length_le (by simp [hbs])
  rw [has6, hbs6]
  rfl

theorem p384AddCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (as bs : List (Arg Val i64)) (has : as.length = 6) (hbs : bs.length = 6)
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ zs, zs.length = 6 →
      bvVals zs = P384Curve448Math.p384_add (argVals as) (argVals bs) →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (p384AddCoreK as bs k) m := by
  unfold p384AddCoreK
  refine addK_spec as bs _ fun s6 c hs6 hadd => ?_
  dsimp only [wp, Op.wp, OpCode.wp, vals]
  refine p384CondSub7_eq_condSubK_spec (s6 ++ [.var (BitVec.ofNat 64 c.val.toNat)])
    (by simp [hs6, has]) k fun zs hzLen hzEq => ?_
  refine hk zs hzLen ?_
  rw [hzEq]
  unfold P384Curve448Math.p384_add
  rw [List.take_of_length_le (by simp [has]), List.take_of_length_le (by simp [hbs]),
    addChain64_eq_wsAdd' 0 _ _ (by simp [has, hbs]), hadd]
  have hc_nat : (Arg.var (BitVec.ofNat 64 c.val.toNat) : Arg Val (.bits 64)).val.toNat =
      c.val.toNat := by cases c.val <;> decide
  simp only [argVals_append, argVals_cons, argVals_nil, hc_nat]

theorem p384SubCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (as bs : List (Arg Val i64)) (has : as.length = 6) (hbs : bs.length = 6)
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ zs, zs.length = 6 →
      bvVals zs = P384Curve448Math.p384_sub (argVals as) (argVals bs) →
      wp Γ Q X (k zs) m) :
    wp Γ Q X (p384SubCoreK as bs k) m := by
  unfold p384SubCoreK
  refine subBorrowK_spec as bs (.imm false) _ fun d6 bw hd6 hsub => ?_
  refine addK_spec d6 p384Limbs6BV _ fun s6 c hs6 hadd => ?_
  refine selectNK_spec bw s6 d6 k (by simp [hs6]) fun zs hzLen hsel _ => ?_
  refine hk zs (by simp [hzLen, hs6, hd6, has]) ?_
  rw [hsel]
  unfold P384Curve448Math.p384_sub
  rw [List.take_of_length_le (by simp [has]), List.take_of_length_le (by simp [hbs])]
  have hsub_m := wsSubBorrow_eq_subChain64 false (argVals as) (argVals bs) (by simp [has, hbs])
  have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
  rw [hf] at hsub
  rw [hsub] at hsub_m
  dsimp only [Bool.toNat_false] at hsub_m
  rw [← hsub_m]
  dsimp only
  rw [← p384Limbs6BV_argVals, addChain64_eq_wsAdd' 0 _ _ (by simp [hd6, has, p384Limbs6BV]), hadd]
  dsimp only
  exact wsSelect'_eq_selectChain64 bw.val (argVals s6) (argVals d6) (by simp [hs6])

private theorem loadNKFrom_of_loadVal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} :
    ∀ (off n : Nat) (xs : List (BitVec 64))
      {k : List (BitVec 64) → Expr Val Cont rs},
      (hlen : xs.length = n) →
      (∀ (i : Nat) (hi : i < n),
        loadVal m i64 (p + BitVec.ofNat 64 (8 * (off + i))) = some (xs[i]'(hlen ▸ hi))) →
      wp Γ Q X (k xs) m →
      wp Γ Q X (loadNKFrom p off n k) m
  | _, 0, [], _, _, _, hk => hk
  | _, 0, _ :: _, _, hl, _, _ => by simp at hl
  | _, _ + 1, [], _, hl, _, _ => by simp at hl
  | off, n + 1, x :: rest, k, hl, hload, hk => by
    have h0 := hload 0 (Nat.zero_lt_succ n)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have hrest : ∀ (i : Nat) (hi : i < n),
        loadVal m i64 (p + BitVec.ofNat 64 (8 * (off + 1 + i))) =
          some (rest[i]'(by simp at hl; omega)) := fun i hi => by
      have h := hload (i + 1) (Nat.succ_lt_succ hi)
      rw [show off + (i + 1) = off + 1 + i by omega] at h
      exact h
    unfold loadNKFrom
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have hp0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [hp0] at h0
      exact ⟨x, h0, loadNKFrom_of_loadVal 1 n rest (by simp at hl; omega) hrest hk⟩
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      t_wp_unfold
      exact ⟨x, h0, loadNKFrom_of_loadVal (off + 1) n rest (by simp at hl; omega) hrest hk⟩

private theorem loadNK_of_loadVal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {p : BitVec 64} {n : Nat} {xs : List (BitVec 64)}
    {k : List (BitVec 64) → Expr Val Cont rs}
    (hlen : xs.length = n)
    (hload : ∀ (i : Nat) (hi : i < n),
      loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'(hlen ▸ hi)))
    (hk : wp Γ Q X (k xs) m) :
    wp Γ Q X (loadNK n p k) m :=
  loadNKFrom_of_loadVal 0 n xs hlen (fun i hi => by simpa using hload i hi) hk

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p384_mul`. -/
theorem p384_mul_correct (Γ : Env) :
    ∀ args m Q X, p384MulSpec args m Q X → Func.spec Γ p384Mul args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨_, hbLt⟩ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, p384Mul]
    refine loadNK_of_loadVal has hloadA ?_
    refine loadNK_of_loadVal hbs hloadB ?_
    refine p384MulCoreK_spec (as.map Arg.var) (bs.map Arg.var) (by simp [has]) (by simp [hbs]) _
      fun zs hzLen hzEq => ?_
    refine storeNK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    rw [argVals_map_var, argVals_map_var] at hzEq
    have ⟨_, hmont, hlt, _⟩ := P384Curve448Math.p384_mul_correct
      (p384Limbs64_bvVals has) (p384Limbs64_bvVals hbs) (by rw [evalSat_bvVals]; exact hbLt)
    simp only [← hzEq, evalSat_bvVals] at hmont hlt
    exact hQ zs m' hzLen ⟨hzEq, hmont, hlt⟩ hm'

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p384_add`. -/
theorem p384_add_correct (Γ : Env) :
    ∀ args m Q X, p384AddSpec args m Q X → Func.spec Γ p384Add args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨haLt, hbLt⟩ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, p384Add]
    refine loadNK_of_loadVal has hloadA ?_
    refine loadNK_of_loadVal hbs hloadB ?_
    refine p384AddCoreK_spec (as.map Arg.var) (bs.map Arg.var) (by simp [has]) (by simp [hbs]) _
      fun zs hzLen hzEq => ?_
    refine storeNK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    rw [argVals_map_var, argVals_map_var] at hzEq
    have ⟨_, hmod, hlt⟩ := P384Curve448Math.p384_add_correct
      (p384Limbs64_bvVals has) (p384Limbs64_bvVals hbs)
      (by rw [evalSat_bvVals]; exact haLt) (by rw [evalSat_bvVals]; exact hbLt)
    simp only [← hzEq, evalSat_bvVals] at hmod hlt
    exact hQ zs m' hzLen ⟨hzEq, hmod, hlt⟩ hm'

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p384_sub`. -/
theorem p384_sub_correct (Γ : Env) :
    ∀ args m Q X, p384SubSpec args m Q X → Func.spec Γ p384Sub args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨haLt, hbLt⟩ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, p384Sub]
    refine loadNK_of_loadVal has hloadA ?_
    refine loadNK_of_loadVal hbs hloadB ?_
    refine p384SubCoreK_spec (as.map Arg.var) (bs.map Arg.var) (by simp [has]) (by simp [hbs]) _
      fun zs hzLen hzEq => ?_
    refine storeNK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    rw [argVals_map_var, argVals_map_var] at hzEq
    have ⟨_, _, hint, hlt⟩ := P384Curve448Math.p384_sub_correct
      (p384Limbs64_bvVals has) (p384Limbs64_bvVals hbs)
      (by rw [evalSat_bvVals]; exact haLt) (by rw [evalSat_bvVals]; exact hbLt)
    simp only [← hzEq, evalSat_bvVals] at hint hlt
    exact hQ zs m' hzLen ⟨hzEq, hint, hlt⟩ hm'

/-! ## 3. Curve448 `8×56` `Core.LowerK` Interval & Aliasing Proofs -/

private def mkBinEnv8 (as bs : List (BitVec 64)) (i : Nat) : Nat :=
  if i < 8 then (as[i]?.getD 0#64).toNat
  else if i < 16 then (bs[i - 8]?.getD 0#64).toNat
  else 0

private theorem check_c448Mul : checkExprsFit64 c448BinB c448MulExprs = true := by t_kernel_rfl
private theorem check_c448Add : checkExprsFit64 c448BinB c448AddExprs = true := by t_kernel_rfl
private theorem check_c448Sub : checkExprsFit64 c448BinB c448SubExprs = true := by t_kernel_rfl

private theorem c448BinInputsAt {pa pb : BitVec 64} {as bs : List (BitVec 64)} {m : Mem 64}
    (has : as.length = 8) (hbs : bs.length = 8)
    (hpa : ∀ (i : Nat) (hi : i < 8),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi)))
    (hpb : ∀ (i : Nat) (hi : i < 8),
      loadVal m i64 (pb + BitVec.ofNat 64 (8 * i)) = some (bs[i]'(hbs ▸ hi))) :
    InputsAt c448BinB (c448BinIns (V := Val) pa pb) (mkBinEnv8 as bs) m := by
  intro i _ hlt
  have hi16 : i < 16 := by
    by_cases h : i < 16
    · exact h
    · simp only [c448BinB, h, ↓reduceIte] at hlt; omega
  by_cases hi8 : i < 8
  · have hget : (c448BinIns (V := Val) pa pb)[i]? = some (pa, i) := by
      match i, hi8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    refine ⟨pa, i, hget, ?_⟩
    have hge : as[i]? = some (as[i]'(has ▸ hi8)) := List.getElem?_eq_getElem (has ▸ hi8)
    have hbv : BitVec.ofNat 64 (mkBinEnv8 as bs i) = as[i]'(has ▸ hi8) := by
      simp only [mkBinEnv8, hi8, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpa i hi8
  · have hj8 : i - 8 < 8 := by omega
    have hget : (c448BinIns (V := Val) pa pb)[i]? = some (pb, i - 8) := by
      match i, hi8, hi16 with
      | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ => rfl
    refine ⟨pb, i - 8, hget, ?_⟩
    have hge : bs[i - 8]? = some (bs[i - 8]'(hbs ▸ hj8)) := List.getElem?_eq_getElem (hbs ▸ hj8)
    have hbv : BitVec.ofNat 64 (mkBinEnv8 as bs i) = bs[i - 8]'(hbs ▸ hj8) := by
      simp only [mkBinEnv8, hi8, hi16, ↓reduceIte, hge, Option.getD_some, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
    rw [hbv]; exact hpb (i - 8) hj8

private theorem c448BinBoundsOk {as bs : List (BitVec 64)}
    (ha : C448BoundBV as) (hb : C448BoundBV bs) :
    ∀ i, (c448BinB i).1 ≤ mkBinEnv8 as bs i ∧ mkBinEnv8 as bs i ≤ (c448BinB i).2 := by
  intro i
  have h57 : c448Hi57 = 2 ^ 57 - 1 := rfl
  by_cases hi8 : i < 8
  · have hi16 : i < 16 := by omega
    have hmem : (as[i]'(by have := ha.1; simp [bvVals] at this; omega)).toNat ∈ bvVals as := by
      exact List.mem_map.mpr ⟨as[i]'(by have := ha.1; simp [bvVals] at this; omega),
        List.getElem_mem _, rfl⟩
    have hlt := ha.2 _ hmem
    have hge : as[i]? = some (as[i]'(by have := ha.1; simp [bvVals] at this; omega)) :=
      List.getElem?_eq_getElem _
    simp only [c448BinB, hi16, ↓reduceIte, mkBinEnv8, hi8, hge, Option.getD_some, h57]
    exact ⟨Nat.zero_le _, by omega⟩
  · by_cases hi16 : i < 16
    · have hj8 : i - 8 < 8 := by omega
      have hmem : (bs[i - 8]'(by have := hb.1; simp [bvVals] at this; omega)).toNat ∈
          bvVals bs :=
        List.mem_map.mpr ⟨bs[i - 8]'(by have := hb.1; simp [bvVals] at this; omega),
          List.getElem_mem _, rfl⟩
      have hlt := hb.2 _ hmem
      have hge : bs[i - 8]? = some (bs[i - 8]'(by have := hb.1; simp [bvVals] at this; omega)) :=
        List.getElem?_eq_getElem _
      simp only [c448BinB, hi16, ↓reduceIte, mkBinEnv8, hi8, hge, Option.getD_some, h57]
      exact ⟨Nat.zero_le _, by omega⟩
    · simp only [c448BinB, hi16, ↓reduceIte, mkBinEnv8, hi8]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem checkExprsFit64_ok' {B : Nat → Nat × Nat} {es : List E}
    (h : checkExprsFit64 B es = true) :
    ∀ e ∈ es, ∃ lo hi, e.rng B = some (lo, hi) ∧ hi < W64 := by
  intro e he
  unfold checkExprsFit64 at h
  rw [List.all_eq_true] at h
  have he' := h e he
  cases hr : e.rng B with
  | none => rw [hr] at he'; cases he'
  | some p =>
    rcases p with ⟨lo, hi⟩
    rw [hr] at he'
    exact ⟨lo, hi, rfl, of_decide_eq_true he'⟩

private theorem list_eq_of_map_ofNat {xs ys : List Nat}
    (h : xs.map Int.ofNat = ys.map Int.ofNat) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢
  | cons x xt ih =>
    cases ys with
    | nil => simp at h
    | cons y yt =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Int.ofNat.inj h.1, ih h.2]

private theorem eval_c448BinCore {Γ : Env} {es : List E}
    {Rel : List (BitVec 64) → List (BitVec 64) → List (BitVec 64) → Prop}
    (hesLen : es.length = 8) (hchk : checkExprsFit64 c448BinB es = true)
    (hrel : ∀ (as bs rs : List (BitVec 64)), as.length = 8 → bs.length = 8 →
      (hrs : rs.length = 8) → C448BoundBV as → C448BoundBV bs →
      (bvVals rs).map Int.ofNat = es.map (E.eval (mkBinEnv8 as bs)) → Rel as bs rs) :
    ∀ args m Q X,
      binAllLayoutsSpec 8 (fun as bs => C448BoundBV as ∧ C448BoundBV bs) Rel args m Q X →
      Func.wp Γ (mkC448BinLowerFn es) args m Q X := by
  have hcs := checkExprsFit64_ok' (B := c448BinB) hchk
  refine binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨ha, hb⟩ hpa hpb hm hQ => ?_
  have hB := c448BinBoundsOk ha hb
  have hin := c448BinInputsAt has hbs hpa hpb
  dsimp only [Func.wp, mkC448BinLowerFn]
  refine lowerListK_spec (B := c448BinB) hB hcs hin (CacheOk.nil c448BinB _)
    fun slots _ hlen hslots _ => ?_
  refine storeArgsK_spec (by simp [hout0, hlen, hesLen]) hm fun m' hm' => ?_
  t_wp_unfold
  let rs := (slots.map Slot.loArg).map Arg.val
  have hrsLen : rs.length = 8 := by simp [rs, hlen, hesLen]
  have hbv : (bvVals rs).map Int.ofNat = es.map (E.eval (mkBinEnv8 as bs)) := by
    apply List.ext_getElem (by simp [bvVals, hrsLen, hesLen])
    intro i h1 h2
    have hi8 : i < 8 := by simp [hesLen] at h2; exact h2
    have hsi := hslots i (by simp [hesLen]; exact hi8)
    simpa [bvVals, rs, Int.ofNat_eq_natCast] using hsi.2.2
  exact hQ rs m' hrsLen (hrel as bs rs has hbs hrsLen ha hb hbv) hm'

private theorem c448CarryChainE_eval (env : Nat → Nat)
    {c0 c1 c2 c3 c4 c5 c6 c7 : E} {n0 n1 n2 n3 n4 n5 n6 n7 : Nat}
    (h0 : c0.eval env = n0) (h1 : c1.eval env = n1) (h2 : c2.eval env = n2)
    (h3 : c3.eval env = n3) (h4 : c4.eval env = n4) (h5 : c5.eval env = n5)
    (h6 : c6.eval env = n6) (h7 : c7.eval env = n7) :
    (c448CarryChainE c0 c1 c2 c3 c4 c5 c6 c7).map (E.eval env) =
      (P384Curve448Math.c448CarryChain [n0, n1, n2, n3, n4, n5, n6, n7]).map Int.ofNat := by
  simp only [c448CarryChainE, List.map_cons, List.map_nil, E.eval, h0, h1, h2, h3, h4, h5, h6, h7,
    P384Curve448Math.c448CarryChain, P384Curve448Math.linearCarry56, P384Curve448Math.W56,
    P384Curve448Math.limb, List.take, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, Int.ofNat_eq_natCast, Nat.add_zero,
    ← Int.natCast_add, ← Int.natCast_ediv, ← Int.natCast_emod]

private theorem c448_limb_lt {xs : List (BitVec 64)} (h : C448BoundBV xs) (i : Nat) (hi : i < 8) :
    P384Curve448Math.limb (bvVals xs) i < 2 ^ 57 := by
  have hlen : (bvVals xs).length = 8 := h.1
  have hget : (bvVals xs)[i]? = some ((bvVals xs)[i]'(hlen ▸ hi)) :=
    List.getElem?_eq_getElem (hlen ▸ hi)
  have hmem : (bvVals xs)[i]'(hlen ▸ hi) ∈ bvVals xs := List.getElem_mem _
  have hlt := h.2 _ hmem
  simpa [P384Curve448Math.limb, List.getD, hget] using hlt

private theorem mkBinEnv8_eq_limbs {as bs : List (BitVec 64)}
    (has : as.length = 8) (hbs : bs.length = 8) :
    (∀ i, i < 8 → mkBinEnv8 as bs i = P384Curve448Math.limb (bvVals as) i) ∧
    (∀ i, i < 8 → mkBinEnv8 as bs (i + 8) = P384Curve448Math.limb (bvVals bs) i) := by
  constructor
  · intro i hi
    have hga : as[i]? = some (as[i]'(has ▸ hi)) := List.getElem?_eq_getElem (has ▸ hi)
    have hgb : (bvVals as)[i]? = some (as[i]'(has ▸ hi)).toNat := by
      simp [bvVals, List.getElem?_map, hga]
    simp only [mkBinEnv8, hi, ↓reduceIte, hga, Option.getD_some,
      P384Curve448Math.limb, List.getD, hgb]
  · intro i hi
    have h1 : ¬ (i + 8 < 8) := by omega
    have h2 : i + 8 < 16 := by omega
    have hgb0 : bs[i]? = some (bs[i]'(hbs ▸ hi)) := List.getElem?_eq_getElem (hbs ▸ hi)
    have hgb : (bvVals bs)[i]? = some (bs[i]'(hbs ▸ hi)).toNat := by
      simp [bvVals, List.getElem?_map, hgb0]
    simp only [mkBinEnv8, h1, h2, ↓reduceIte, Nat.add_sub_cancel, hgb0, Option.getD_some,
      P384Curve448Math.limb, List.getD, hgb]

/-- Four-layout aliasing correctness for `c448_mul` (limb-exact with Karatsuba `c448_mul`). -/
theorem c448_mul_correct (Γ : Env) :
    ∀ args m Q X, c448MulSpec args m Q X → Func.spec Γ c448Mul args m Q X :=
  eval_c448BinCore rfl check_c448Mul fun as bs rs has hbs _ ha hb hbv => by
    have ⟨heA, heB⟩ := mkBinEnv8_eq_limbs has hbs
    have hsol : c448MulExprs.map (E.eval (mkBinEnv8 as bs)) =
        (P384Curve448Math.c448_solinas_mul (bvVals as) (bvVals bs)).map Int.ofNat := by
      unfold c448MulExprs P384Curve448Math.c448_solinas_mul P384Curve448Math.c448SolinasCols
      dsimp only
      refine c448CarryChainE_eval (mkBinEnv8 as bs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [E.eval,
          heA 0 (by decide), heA 1 (by decide), heA 2 (by decide), heA 3 (by decide),
          heA 4 (by decide), heA 5 (by decide), heA 6 (by decide), heA 7 (by decide),
          heB 0 (by decide), heB 1 (by decide), heB 2 (by decide), heB 3 (by decide),
          heB 4 (by decide), heB 5 (by decide), heB 6 (by decide), heB 7 (by decide),
          ← Int.natCast_add, ← Int.natCast_mul, Nat.two_mul]
    have hkar : bvVals rs = P384Curve448Math.c448_mul (bvVals as) (bvVals bs) := by
      have hs := list_eq_of_map_ofNat (hbv.trans hsol)
      rw [hs, P384Curve448Math.c448_mul_eq_solinas_mul]
    have ⟨hbnd, hmod⟩ := P384Curve448Math.c448_mul_correct ha hb
    exact ⟨hkar, by rw [C448BoundBV, hkar]; exact hbnd, by rw [c448EvalBV, hkar]; exact hmod⟩

/-- Four-layout aliasing correctness for `c448_add`. -/
theorem c448_add_correct (Γ : Env) :
    ∀ args m Q X, c448AddSpec args m Q X → Func.spec Γ c448Add args m Q X :=
  eval_c448BinCore rfl check_c448Add fun as bs rs has hbs _ ha hb hbv => by
    have ⟨heA, heB⟩ := mkBinEnv8_eq_limbs has hbs
    have hadd_i : c448AddExprs.map (E.eval (mkBinEnv8 as bs)) =
        (P384Curve448Math.c448_add (bvVals as) (bvVals bs)).map Int.ofNat := by
      unfold c448AddExprs P384Curve448Math.c448_add
      refine c448CarryChainE_eval (mkBinEnv8 as bs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [E.eval,
          heA 0 (by decide), heA 1 (by decide), heA 2 (by decide), heA 3 (by decide),
          heA 4 (by decide), heA 5 (by decide), heA 6 (by decide), heA 7 (by decide),
          heB 0 (by decide), heB 1 (by decide), heB 2 (by decide), heB 3 (by decide),
          heB 4 (by decide), heB 5 (by decide), heB 6 (by decide), heB 7 (by decide),
          ← Int.natCast_add]
    have hadd : bvVals rs = P384Curve448Math.c448_add (bvVals as) (bvVals bs) :=
      list_eq_of_map_ofNat (hbv.trans hadd_i)
    have ⟨hbnd, hmod⟩ := P384Curve448Math.c448_add_correct ha hb
    exact ⟨hadd, by rw [C448BoundBV, hadd]; exact hbnd, by rw [c448EvalBV, hadd]; exact hmod⟩

/-- Four-layout aliasing correctness for `c448_sub`. -/
theorem c448_sub_correct (Γ : Env) :
    ∀ args m Q X, c448SubSpec args m Q X → Func.spec Γ c448Sub args m Q X :=
  eval_c448BinCore rfl check_c448Sub fun as bs rs has hbs _ ha hb hbv => by
    have ⟨heA, heB⟩ := mkBinEnv8_eq_limbs has hbs
    have hsub_i : c448SubExprs.map (E.eval (mkBinEnv8 as bs)) =
        (P384Curve448Math.c448_sub (bvVals as) (bvVals bs)).map Int.ofNat := by
      unfold c448SubExprs P384Curve448Math.c448_sub
      have hb0 := c448_limb_lt hb 0 (by decide)
      have hb1 := c448_limb_lt hb 1 (by decide)
      have hb2 := c448_limb_lt hb 2 (by decide)
      have hb3 := c448_limb_lt hb 3 (by decide)
      have hb4 := c448_limb_lt hb 4 (by decide)
      have hb5 := c448_limb_lt hb 5 (by decide)
      have hb6 := c448_limb_lt hb 6 (by decide)
      have hb7 := c448_limb_lt hb 7 (by decide)
      have hc0 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 0 = 0x3fffffffffffffc := rfl
      have hc1 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 1 = 0x3fffffffffffffc := rfl
      have hc2 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 2 = 0x3fffffffffffffc := rfl
      have hc3 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 3 = 0x3fffffffffffffc := rfl
      have hc4 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 4 = 0x3fffffffffffff8 := rfl
      have hc5 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 5 = 0x3fffffffffffffc := rfl
      have hc6 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 6 = 0x3fffffffffffffc := rfl
      have hc7 : P384Curve448Math.limb P384Curve448Math.c448Balance4p 7 = 0x3fffffffffffffc := rfl
      refine c448CarryChainE_eval (mkBinEnv8 as bs) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        (simp only [E.eval, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
          heA 0 (by decide), heA 1 (by decide), heA 2 (by decide), heA 3 (by decide),
          heA 4 (by decide), heA 5 (by decide), heA 6 (by decide), heA 7 (by decide),
          heB 0 (by decide), heB 1 (by decide), heB 2 (by decide), heB 3 (by decide),
          heB 4 (by decide), heB 5 (by decide), heB 6 (by decide), heB 7 (by decide)];
         omega)
    have hsub : bvVals rs = P384Curve448Math.c448_sub (bvVals as) (bvVals bs) :=
      list_eq_of_map_ofNat (hbv.trans hsub_i)
    have ⟨hbnd, hnat, hint⟩ := P384Curve448Math.c448_sub_correct ha hb
    exact ⟨hsub, by rw [C448BoundBV, hsub]; exact hbnd,
      by rw [c448EvalBV, hsub]; exact hnat, by rw [c448EvalBV, hsub]; exact hint⟩

/-! ## 4. Parametric `Func.Wf` & Closed `ModuleOk` -/

theorem p384Mul_wf : Func.Wf p384Mul := by t_wf_reify
theorem p384Add_wf : Func.Wf p384Add := by t_wf_reify
theorem p384Sub_wf : Func.Wf p384Sub := by t_wf_reify
theorem c448Mul_wf : Func.Wf c448Mul := by t_wf_reify
theorem c448Add_wf : Func.Wf c448Add := by t_wf_reify
theorem c448Sub_wf : Func.Wf c448Sub := by t_wf_reify
theorem p384C448Module_checkAcyclic : p384C448Module.checkAcyclic = true := by t_kernel_rfl

/-- Closed `ModuleOk` proof for `p384C448Module` (`<= std3`). -/
theorem p384C448_moduleOk : ModuleOk p384C448Env p384C448Module :=
  Module.moduleOk_of_checkAcyclic p384C448Module_checkAcyclic
    (fun f hf => by
      simp only [p384C448Module, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p384Mul_wf
      · exact p384Add_wf
      · exact p384Sub_wf
      · exact c448Mul_wf
      · exact c448Add_wf
      · exact c448Sub_wf)
    (fun f hf => by
      simp only [p384C448Module, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact p384_mul_correct p384C448Env
      · exact p384_add_correct p384C448Env
      · exact p384_sub_correct p384C448Env
      · exact c448_mul_correct p384C448Env
      · exact c448_add_correct p384C448Env
      · exact c448_sub_correct p384C448Env)

/-! ## 5. DOIT Constant-Time Proofs (`fnIsDoitSafe` & `Func.IsCT`) -/

theorem p384Mul_doitSafe : fnIsDoitSafe p384MulFn = true := by t_kernel_rfl
theorem p384Add_doitSafe : fnIsDoitSafe p384AddFn = true := by t_kernel_rfl
theorem p384Sub_doitSafe : fnIsDoitSafe p384SubFn = true := by t_kernel_rfl
theorem c448Mul_doitSafe : fnIsDoitSafe c448MulFn = true := by t_kernel_rfl
theorem c448Add_doitSafe : fnIsDoitSafe c448AddFn = true := by t_kernel_rfl
theorem c448Sub_doitSafe : fnIsDoitSafe c448SubFn = true := by t_kernel_rfl

private theorem bv64_add_8mul_succ'' (p : BitVec 64) (off : Nat) :
    p + BitVec.ofNat 64 (8 * off) + 8 = p + BitVec.ofNat 64 (8 * (off + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  grind

private theorem loadNKFrom_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {p : BitVec 64} :
    ∀ (off n : Nat) (xs : List (BitVec 64)) {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
      {k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs},
      xs.length = n →
      (array64 (p + BitVec.ofNat 64 (8 * off)) xs ⋆ R) m →
      wpGen ObsSem.ct Γ Q X (k xs) m (tr ++ loadNLeak p off n) →
      wpGen ObsSem.ct Γ Q X (loadNKFrom p off n k) m tr
  | _, 0, [], _, _, _, _, _, _, hk => by simpa [loadNKFrom, loadNLeak] using hk
  | _, 0, _ :: _, _, _, _, _, hl, _, _ => by simp at hl
  | _, _ + 1, [], _, _, _, _, hl, _, _ => by simp at hl
  | off, n + 1, x :: rest, R, m, tr, k, hl, hm, hk => by
    have hl' : rest.length = n := by simp at hl; omega
    rw [array64_cons, sep_assoc] at hm
    have hload : loadVal m i64 (p + BitVec.ofNat 64 (8 * off)) = some x := loadVal_cell64 hm
    have hmRest : (array64 (p + BitVec.ofNat 64 (8 * (off + 1))) rest ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * off)) x ⋆ R)) m := by
      rw [← bv64_add_8mul_succ'']; exact sep_ac hm
    unfold loadNKFrom
    by_cases hoff : off = 0
    · subst hoff
      simp only [beq_self_eq_true, ↓reduceIte]
      have h0 : p + BitVec.ofNat 64 (8 * 0) = p := by simp
      rw [h0] at hload
      refine ⟨x, hload, ?_⟩
      change wpGen ObsSem.ct Γ Q X (loadNKFrom p 1 n fun xs => k (x :: xs)) m (tr ++ [.load i64 p])
      refine loadNKFrom_ct 1 n rest hl' hmRest ?_
      simpa [loadNLeak, h0, List.append_assoc] using hk
    · simp only [beq_iff_eq, hoff, ↓reduceIte]
      refine ⟨rfl, x, hload, ?_⟩
      change wpGen ObsSem.ct Γ Q X (loadNKFrom p (off + 1) n fun xs => k (x :: xs)) m
        (tr ++ [.load i64 (p + BitVec.ofNat 64 (8 * off))])
      refine loadNKFrom_ct (off + 1) n rest hl' hmRest ?_
      simpa [loadNLeak, List.append_assoc] using hk

private theorem p384WbwLoopK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (b : List (Arg Val i64)) (hb : b.length = 6) :
    ∀ (as acc : List (Arg Val i64)) (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs),
      acc.length = 7 →
      (∀ out, out.length = 7 → wpGen ObsSem.ct Γ Q X (k out) m tr) →
      wpGen ObsSem.ct Γ Q X (p384WbwLoopK acc b as k) m tr
  | [], acc, k, hacc, hk => hk acc hacc
  | ai :: rest, acc, k, hacc, hk => by
    unfold p384WbwLoopK p384WbwStep7K p384AddMulLimbK p384MontStep7K p384Quot64K
    refine productScanRawK_len_ct _ _ _ _ _ _ fun lo6 h' c' o' hlo6 => ?_
    refine addcOptK_ct _ _ _ _ fun t1 k1 => ?_
    refine addcOptK_ct _ _ _ _ fun v6 k2 => ?_
    dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
    refine ⟨rfl, rfl, rfl, rfl, rfl, productScanRawK_len_ct _ _ _ _ _ _ fun mlo _ _ _ hmlo => ?_⟩
    refine addcOptK_ct _ _ _ _ fun _ _ => ?_
    refine addcOptK_ct _ _ _ _ fun _ _ => ?_
    dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
    have hmlo6 : mlo.length = 6 := by simpa [p384Limbs6BV] using hmlo
    refine ⟨rfl, rfl, rfl, rfl, p384WbwLoopK_ct b hb rest _ k (by simp [hmlo6]) hk⟩

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p384_mul`. -/
theorem p384Mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P384BinSec)
      Γ p384Mul (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 6 ∧ sec.bs.length = 6 ∧ sec.out0.length = 6 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p384BinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only [Func.wpGen, p384Mul, loadNK] at has hbs hout hm ⊢
  have h0a : pa + BitVec.ofNat 64 (8 * 0) = pa := by simp
  have h0b : pb + BitVec.ofNat 64 (8 * 0) = pb := by simp
  have h0o : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  have hma : (array64 (pa + BitVec.ofNat 64 (8 * 0)) as ⋆
      (array64 out out0 ⋆ array64 pb bs ⋆ R)) m := by rw [h0a]; exact sep_ac hm
  have hmb : (array64 (pb + BitVec.ofNat 64 (8 * 0)) bs ⋆
      (array64 out out0 ⋆ array64 pa as ⋆ R)) m := by rw [h0b]; exact sep_ac hm
  have hmo : (array64 (out + BitVec.ofNat 64 (8 * 0)) out0 ⋆
      (array64 pa as ⋆ array64 pb bs ⋆ R)) m := by rw [h0o]; exact sep_ac hm
  refine loadNKFrom_ct 0 6 as has hma ?_
  refine loadNKFrom_ct 0 6 bs hbs hmb ?_
  unfold p384MulCoreK
  refine p384WbwLoopK_ct (bs.map Arg.var) (by simp [hbs]) (as.map Arg.var) _ _ rfl
    fun acc7 hacc7 => ?_
  refine condSubK_len_ct 6 acc7 p384Limbs7BV (by omega) _ fun zs hzs => ?_
  refine storeArgsFromK_ct 0 out0 (zs.map Arg.var) (by simp [hout, hzs]) hmo fun _ => ?_
  change tr₀ ++ _ ++ _ ++ _ = _
  simp only [p384BinLeak, List.length_map, hzs, List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p384_add`. -/
theorem p384Add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P384BinSec)
      Γ p384Add (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 6 ∧ sec.bs.length = 6 ∧ sec.out0.length = 6 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p384BinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only [Func.wpGen, p384Add, loadNK] at has hbs hout hm ⊢
  have h0a : pa + BitVec.ofNat 64 (8 * 0) = pa := by simp
  have h0b : pb + BitVec.ofNat 64 (8 * 0) = pb := by simp
  have h0o : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  have hma : (array64 (pa + BitVec.ofNat 64 (8 * 0)) as ⋆
      (array64 out out0 ⋆ array64 pb bs ⋆ R)) m := by rw [h0a]; exact sep_ac hm
  have hmb : (array64 (pb + BitVec.ofNat 64 (8 * 0)) bs ⋆
      (array64 out out0 ⋆ array64 pa as ⋆ R)) m := by rw [h0b]; exact sep_ac hm
  have hmo : (array64 (out + BitVec.ofNat 64 (8 * 0)) out0 ⋆
      (array64 pa as ⋆ array64 pb bs ⋆ R)) m := by rw [h0o]; exact sep_ac hm
  refine loadNKFrom_ct 0 6 as has hma ?_
  refine loadNKFrom_ct 0 6 bs hbs hmb ?_
  unfold p384AddCoreK
  refine addK_len_ct _ _ _ fun s6 c hs6 => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, condSubK_len_ct 6 _ _ (by simp [hs6, has]) _ fun zs hzs => ?_⟩
  refine storeArgsFromK_ct 0 out0 (zs.map Arg.var) (by simp [hout, hzs]) hmo fun _ => ?_
  change tr₀ ++ _ ++ _ ++ _ = _
  simp only [p384BinLeak, List.length_map, hzs, List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p384_sub`. -/
theorem p384Sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P384BinSec)
      Γ p384Sub (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 6 ∧ sec.bs.length = 6 ∧ sec.out0.length = 6 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p384BinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only [Func.wpGen, p384Sub, loadNK] at has hbs hout hm ⊢
  have h0a : pa + BitVec.ofNat 64 (8 * 0) = pa := by simp
  have h0b : pb + BitVec.ofNat 64 (8 * 0) = pb := by simp
  have h0o : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  have hma : (array64 (pa + BitVec.ofNat 64 (8 * 0)) as ⋆
      (array64 out out0 ⋆ array64 pb bs ⋆ R)) m := by rw [h0a]; exact sep_ac hm
  have hmb : (array64 (pb + BitVec.ofNat 64 (8 * 0)) bs ⋆
      (array64 out out0 ⋆ array64 pa as ⋆ R)) m := by rw [h0b]; exact sep_ac hm
  have hmo : (array64 (out + BitVec.ofNat 64 (8 * 0)) out0 ⋆
      (array64 pa as ⋆ array64 pb bs ⋆ R)) m := by rw [h0o]; exact sep_ac hm
  refine loadNKFrom_ct 0 6 as has hma ?_
  refine loadNKFrom_ct 0 6 bs hbs hmb ?_
  unfold p384SubCoreK
  refine subBorrowK_len_ct _ _ _ _ fun d6 bw hd6 => ?_
  refine addK_len_ct _ _ _ fun s6 _ hs6 => ?_
  refine selectNK_len_ct bw s6 d6 _ (by omega) fun zs hzs => ?_
  have hzs6 : zs.length = 6 := by simp [hzs, hs6, hd6, has]
  refine storeArgsFromK_ct 0 out0 (zs.map Arg.var) (by simp [hout, hzs6]) hmo fun _ => ?_
  change tr₀ ++ _ ++ _ ++ _ = _
  simp only [p384BinLeak, List.length_map, hzs6, List.append_assoc]

private theorem c448BinLowerFn_isCT (Γ : WpEnvG LeakTrace) (es : List E) (hes : es.length = 8) :
    Func.IsCT Γ (mkC448BinLowerFn es)
      (fun (out, pa, pb) _ => (out, pa, pb, ())) (fun _ sec => sec.m)
      C448BinCtValid (c448BinLeak es) := by
  intro ⟨out, pa, pb⟩ sec tr₀ ⟨hpa, hpb, old, R, hold, hm⟩
  dsimp only [Func.wpGen, mkC448BinLowerFn, c448BinLeak]
  have hins : ∀ (i : Nat) p off, (c448BinIns (V := Val) pa pb)[i]? = some (p, off) →
      ∃ v, loadVal sec.m i64 (p + BitVec.ofNat 64 (8 * off)) = some v := by
    intro i p off hg
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp [c448BinIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpa _ (by omega)
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [c448BinIns] at hg; rcases hg with ⟨rfl, rfl⟩; exact hpb _ (by omega)
    | _ + 16 => simp [c448BinIns] at hg
  refine lowerListK_ct hins es [] tr₀ _ fun slots _ hlen _ => ?_
  have h0 : out + BitVec.ofNat 64 (8 * 0) = out := by simp
  refine storeArgsFromK_ct 0 old (slots.map Slot.loArg) (by simp [hold, hlen, hes])
    (h0.symm ▸ hm) fun _ => ?_
  change tr₀ ++ _ ++ _ = _
  simp only [List.length_map, hlen, List.map_nil, List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `c448_mul`. -/
theorem c448Mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ c448Mul (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) C448BinCtValid (c448BinLeak c448MulExprs) :=
  c448BinLowerFn_isCT Γ c448MulExprs rfl

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `c448_add`. -/
theorem c448Add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ c448Add (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) C448BinCtValid (c448BinLeak c448AddExprs) :=
  c448BinLowerFn_isCT Γ c448AddExprs rfl

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `c448_sub`. -/
theorem c448Sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT Γ c448Sub (fun (out, pa, pb) _ => (out, pa, pb, ()))
      (fun _ sec => sec.m) C448BinCtValid (c448BinLeak c448SubExprs) :=
  c448BinLowerFn_isCT Γ c448SubExprs rfl

end

end LeanQbe.T.Examples.FiatCrypto.P384Curve448
