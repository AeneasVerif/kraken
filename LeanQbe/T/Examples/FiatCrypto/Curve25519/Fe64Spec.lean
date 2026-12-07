module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatKSpec
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64Math
public import LeanQbe.T.Examples.FiatCrypto.Curve25519.Fe64
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Arith

/-!
# Functional Correctness, Aliasing, `ModuleOk`, & DOIT CT for Curve25519 `4×64` (`Fe64Spec`)

Proves end-to-end `<= std3` verification for all four saturated `4×64` Curve25519 Solinas kernels
(`fe64_mul`, `fe64_sqr`, `fe64_add`, `fe64_sub`):
1. Limb-exact refinement of `Fe64Math.fe64_{mul,sqr,add,sub}` and modular correctness modulo
   `Fe64Math.p25519 = 2^255 - 19` across all 4 binary / 2 unary pointer-aliasing layouts
   (`Spec.or` via `Kit.binAllLayoutsSpec` / `Kit.unaryAllLayoutsSpec`).
2. Parametric `Func.Wf` and closed `fe64_moduleOk : ModuleOk fe64Env fe64Module`.
3. Static `fnIsDoitSafe = true` (`by t_kernel_rfl`) and semantic `Func.IsCT` (`ObsSem.ct`)
   constant-time contracts plus 2-run noninterference (`Func.ct_noninterference`).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.Curve25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-- Postcondition relation for `fe64_mul`: limb-exact equality with `Fe64Math.fe64_mul` and
modular congruence `limbsVal rs % p25519 = (limbsVal as * limbsVal bs) % p25519`. -/
def fe64MulRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = Fe64Math.fe64_mul (bvVals as) (bvVals bs) ∧
  limbsVal rs % Fe64Math.p25519 = (limbsVal as * limbsVal bs) % Fe64Math.p25519

/-- Postcondition relation for `fe64_sqr`: limb-exact equality with `Fe64Math.fe64_sqr` (and
`Fe64Math.fe64_mul a a`) plus modular congruence. -/
def fe64SqrRel (as rs : List (BitVec 64)) : Prop :=
  bvVals rs = Fe64Math.fe64_sqr (bvVals as) ∧
  bvVals rs = Fe64Math.fe64_mul (bvVals as) (bvVals as) ∧
  limbsVal rs % Fe64Math.p25519 = (limbsVal as * limbsVal as) % Fe64Math.p25519

/-- Postcondition relation for `fe64_add`: limb-exact equality with `Fe64Math.fe64_add` and
modular sum congruence for all 4-limb `< 2^256` inputs. -/
def fe64AddRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = Fe64Math.fe64_add (bvVals as) (bvVals bs) ∧
  limbsVal rs % Fe64Math.p25519 = (limbsVal as + limbsVal bs) % Fe64Math.p25519

/-- Postcondition relation for `fe64_sub`: limb-exact equality with `Fe64Math.fe64_sub` and
modular difference congruence for all 4-limb `< 2^256` inputs. -/
def fe64SubRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = Fe64Math.fe64_sub (bvVals as) (bvVals bs) ∧
  (limbsVal rs + limbsVal bs) % Fe64Math.p25519 = limbsVal as % Fe64Math.p25519 ∧
  (limbsVal rs : Int) % (Fe64Math.p25519 : Int) =
    ((limbsVal as : Int) - (limbsVal bs : Int)) % (Fe64Math.p25519 : Int)

/-- Four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `fe64_mul`. -/
def fe64MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 4 (fun _ _ => True) fe64MulRel

/-- Two-layout `Spec.or` specification (`disjoint ∨ out=a`) for `fe64_sqr`. -/
def fe64SqrSpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 4 (fun _ => True) fe64SqrRel

/-- Four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `fe64_add`. -/
def fe64AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 4 (fun _ _ => True) fe64AddRel

/-- Four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `fe64_sub`. -/
def fe64SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 4 (fun _ _ => True) fe64SubRel

/-- Contract environment for `fe64Module`. -/
def fe64Env : Env
  | "fe64_mul", [.bits 64, .bits 64, .bits 64], [] => fe64MulSpec
  | "fe64_sqr", [.bits 64, .bits 64],           [] => fe64SqrSpec
  | "fe64_add", [.bits 64, .bits 64, .bits 64], [] => fe64AddSpec
  | "fe64_sub", [.bits 64, .bits 64, .bits 64], [] => fe64SubSpec
  | _, _, _ => fun _ _ _ _ => False

/-- Public 4-load leakage trace for `load4K p`. -/
def fe64Load4Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64), .load i64 (p + 24#64)]

/-- Public 4-store leakage trace for `storeArgsK p` on 4 limbs. -/
def fe64Store4Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64)]

/-- Public leakage trace for binary `fe64_{mul,add,sub}`: 8 loads + 4 stores, `0` branches. -/
def fe64BinLeak (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  fe64Load4Leak pub.2.1 ++ fe64Load4Leak pub.2.2 ++ fe64Store4Leak pub.1

/-- Public leakage trace for unary `fe64_sqr`: 4 loads + 4 stores, `0` branches. -/
def fe64UnaryLeak (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  fe64Load4Leak pub.2 ++ fe64Store4Leak pub.1

/-- Secret witness state for binary `fe64_{mul,add,sub}` constant-time contracts. -/
structure Fe64BinSec where
  as : List (BitVec 64)
  bs : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Secret witness state for unary `fe64_sqr` constant-time contract. -/
structure Fe64UnarySec where
  as : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

end

/-! ## 1. Pure Valuation Bridges (`Fe64Math.evalSat ↔ WS.eval / limbsArg / limbsVal`) -/

public section

private theorem list4_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem list5_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 5) :
    ∃ x0 x1 x2 x3 x4, xs = [x0, x1, x2, x3, x4] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, rfl⟩

private theorem list6_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 6) :
    ∃ x0 x1 x2 x3 x4 x5, xs = [x0, x1, x2, x3, x4, x5] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, rfl⟩

private theorem list8_arg_eq {xs : List (Arg Val i64)} (h : xs.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, xs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rcases xs with
    _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at h
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

private theorem evalSat_eq_wsEval : ∀ xs : List Nat,
    Fe64Math.evalSat xs = WS.eval WS.bound64 xs
  | [] => rfl
  | x :: xs => by
    change x + 2 ^ 64 * Fe64Math.evalSat xs = x + 2 ^ 64 * WS.eval WS.bound64 xs
    rw [evalSat_eq_wsEval xs]

private theorem evalSat_argVals (xs : List (Arg Val i64)) :
    Fe64Math.evalSat (argVals xs) = limbsArg xs := by
  rw [evalSat_eq_wsEval, eval_argVals]

private theorem evalSat_bvVals (xs : List (BitVec 64)) :
    Fe64Math.evalSat (bvVals xs) = limbsVal xs := by
  rw [evalSat_eq_wsEval, eval_bvVals]

private theorem fe64Limbs64_argVals {n : Nat} {xs : List (Arg Val i64)} (h : xs.length = n) :
    Fe64Math.Limbs64 n (argVals xs) := by
  have hw := limbs64_argVals h
  exact ⟨hw.1, hw.2⟩

private theorem fe64Limbs64_bvVals {n : Nat} {xs : List (BitVec 64)} (h : xs.length = n) :
    Fe64Math.Limbs64 n (bvVals xs) := by
  have hw := limbs64_bvVals h
  exact ⟨hw.1, hw.2⟩

private theorem bvVals_map_argVal (xs : List (Arg Val i64)) :
    bvVals (xs.map Arg.val) = argVals xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [bvVals, argVals]

private theorem limbsArg_lt_pow (xs : List (Arg Val i64)) :
    limbsArg xs < 2 ^ (64 * xs.length) := by
  rw [limbsArg_eq_limbsVal]
  simpa [List.length_map] using limbsVal_lt_pow (xs.map Arg.val)

private theorem limbsArg4_lt (a0 a1 a2 a3 : Arg Val i64) :
    limbsArg [a0, a1, a2, a3] < 2 ^ 256 :=
  (congrArg (2 ^ ·) (rfl : 64 * ([a0, a1, a2, a3] : List (Arg Val i64)).length = 256)) ▸
    limbsArg_lt_pow [a0, a1, a2, a3]

private theorem productScan_to_limbsArg
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (zs : List (Arg Val i64)) (top : Arg Val i64)
    (hlen : zs.length = pps.length)
    (hlo : argVals zs = (WS.productScan WS.bound64 (argVals acc) (pairVals pps)
      h.val.toNat c.val.toNat o.val.toNat).1)
    (htop : top.val.toNat = (WS.productScan WS.bound64 (argVals acc) (pairVals pps)
      h.val.toNat c.val.toNat o.val.toNat).2) :
    limbsArg (zs ++ [top]) =
      limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
        WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) := by
  have hps := WS.product_scan_correct WS.bound64_pos (argVals acc) (pairVals pps)
    h.val.toNat c.val.toNat o.val.toNat
  dsimp only at hps
  rw [hps] at hlo htop
  dsimp only at hlo htop
  rw [← eval_argVals, argVals_append, WS.eval_app, argVals_length, hlen, WS.skipn_bound64,
    hlo, WS.eval_encode WS.bound64_pos]
  simp only [argVals_cons, argVals_nil, WS.eval, Nat.mul_zero, Nat.add_zero, htop,
    pairVals_length]
  rw [Nat.mod_add_div, ← argVals_take, eval_argVals]

private theorem productScan_hi_lt
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (hlt : limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
      WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) <
        2 ^ (64 * (pps.length + 1))) :
    (WS.productScan WS.bound64 (argVals acc) (pairVals pps)
      h.val.toNat c.val.toNat o.val.toNat).2 < 2 ^ 64 := by
  have hps := WS.product_scan_correct WS.bound64_pos (argVals acc) (pairVals pps)
    h.val.toNat c.val.toNat o.val.toNat
  dsimp only at hps
  rw [hps]
  dsimp only
  rw [pairVals_length, ← argVals_take, eval_argVals, WS.weight_bound64]
  have hpow : 2 ^ (64 * (pps.length + 1)) = 2 ^ (64 * pps.length) * 2 ^ 64 := by
    rw [Nat.mul_succ, Nat.pow_add]
  rw [hpow] at hlt
  exact Nat.div_lt_of_lt_mul hlt

/-- Abstract-list wrapper around `productScanK_spec` so `WS.productScan` never unfolds on concrete
lists during kernel checking. -/
private theorem productScanK_limbsArg_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (hlt : limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
      WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) < 2 ^ (64 * (pps.length + 1)))
    (k : List (Arg Val i64) → Arg Val i64 → Arg Val .bool → Arg Val .bool → Expr Val Cont rs)
    (hk : ∀ zs top c1 c2,
      zs.length = pps.length →
      limbsArg (zs ++ [top]) =
        limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
          WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) →
      wp Γ Q X (k zs top c1 c2) m) :
    wp Γ Q X (productScanK acc pps h c o k) m := by
  refine productScanK_spec acc pps h c o k fun zs top c1 c2 hlen hlo _ htop => ?_
  have hhi := productScan_hi_lt acc pps h c o hlt
  exact hk zs top c1 c2 hlen (productScan_to_limbsArg acc pps h c o zs top hlen hlo (htop hhi).1)

private theorem eval_mulRow4 (a0 a1 a2 a3 b : Arg Val i64) :
    WS.eval WS.bound64 ((pairVals [(a0, b), (a1, b), (a2, b), (a3, b)]).map fun p => p.1 * p.2) =
      limbsArg [a0, a1, a2, a3] * b.val.toNat := by
  simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil,
    WS.eval, WS.tl_bound64, limbsArg_cons, limbsArg_nil]
  have hB : WS.bound64 0 = 2 ^ 64 := rfl
  rw [hB]
  generalize (2 : Nat) ^ 64 = W
  grind

private theorem mulRow4_lt_pow320 {A Bv acc : Nat}
    (hA : A < 2 ^ 256) (hB : Bv < 2 ^ 64) (hacc : acc < 2 ^ 256) :
    acc + A * Bv < 2 ^ (64 * 5) := by
  have hpow : 2 ^ (64 * 5) = 2 ^ 256 * 2 ^ 64 := by decide
  rw [hpow]
  have h1 : A * Bv + acc < 2 ^ 256 * Bv + 2 ^ 256 :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right Bv (Nat.le_of_lt hA)) hacc
  have h2 : 2 ^ 256 * Bv + 2 ^ 256 ≤ 2 ^ 256 * 2 ^ 64 := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hB
  omega

private theorem wsAdd4_eq_fe64Add4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    WS.add' WS.bound64 0 [a0, a1, a2, a3] [b0, b1, b2, b3] =
      Fe64Math.add4 [a0, a1, a2, a3] [b0, b1, b2, b3] := rfl

private theorem wsSubBorrow_step (bin : Bool) (a b : Nat) (as bs : List Nat) :
    ∃ bo : Bool,
      bo.toNat = (Fe64Math.subBorrow64 bin.toNat a b).2 ∧
      WS.subBorrow WS.bound64 bin (a :: as) (b :: bs) =
        ((Fe64Math.subBorrow64 bin.toNat a b).1 :: (WS.subBorrow WS.bound64 bo as bs).1,
         (WS.subBorrow WS.bound64 bo as bs).2) := by
  refine ⟨decide (a < b + bin.toNat), ?_, ?_⟩
  · dsimp only [Fe64Math.subBorrow64]
    by_cases h : b + bin.toNat ≤ a <;>
      simp [h, show (a < b + bin.toNat) ↔ ¬ (b + bin.toNat ≤ a) by omega]
  · simp only [WS.subBorrow, WS.tl_bound64, List.headD, List.tail, Fe64Math.subBorrow64]
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    rw [hB]
    by_cases h : b + bin.toNat ≤ a <;>
      simp [h, show (a < b + bin.toNat) ↔ ¬ (b + bin.toNat ≤ a) by omega]

private theorem wsSubBorrow4_eq_fe64Sub4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    let (ds, bw) := WS.subBorrow WS.bound64 false [a0, a1, a2, a3] [b0, b1, b2, b3]
    (ds, bw.toNat) = Fe64Math.sub4 [a0, a1, a2, a3] [b0, b1, b2, b3] := by
  obtain ⟨bo0, hw0, h0⟩ := wsSubBorrow_step false a0 b0 [a1, a2, a3] [b1, b2, b3]
  obtain ⟨bo1, hw1, h1⟩ := wsSubBorrow_step bo0 a1 b1 [a2, a3] [b2, b3]
  obtain ⟨bo2, hw2, h2⟩ := wsSubBorrow_step bo1 a2 b2 [a3] [b3]
  obtain ⟨bo3, hw3, h3⟩ := wsSubBorrow_step bo2 a3 b3 [] []
  rw [h0, h1, h2, h3]
  simp only [WS.subBorrow, Bool.toNat_false, Fe64Math.sub4, Fe64Math.limb,
    List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD] at hw0 hw1 hw2 hw3 ⊢
  rw [hw0] at hw1 ⊢; rw [hw1] at hw2 ⊢; rw [hw2] at hw3 ⊢; rw [hw3]

private theorem mul4x4_poly (W Av b0 b1 b2 b3 r0 r1 r2 r3 r4 r5 r6 r7
    t1 t2 t3 t4 u1 u2 u3 u4 v1 v2 v3 v4 : Nat)
    (h0 : r0 + W * (t1 + W * (t2 + W * (t3 + W * t4))) = Av * b0)
    (h1 : r1 + W * (u1 + W * (u2 + W * (u3 + W * u4))) =
      t1 + W * (t2 + W * (t3 + W * t4)) + Av * b1)
    (h2 : r2 + W * (v1 + W * (v2 + W * (v3 + W * v4))) =
      u1 + W * (u2 + W * (u3 + W * u4)) + Av * b2)
    (h3 : r3 + W * (r4 + W * (r5 + W * (r6 + W * r7))) =
      v1 + W * (v2 + W * (v3 + W * v4)) + Av * b3) :
    r0 + W * (r1 + W * (r2 + W * (r3 + W * (r4 + W * (r5 + W * (r6 + W * r7)))))) =
      Av * (b0 + W * (b1 + W * (b2 + W * b3))) := by
  generalize t1 + W * (t2 + W * (t3 + W * t4)) = T at h0 h1
  generalize u1 + W * (u2 + W * (u3 + W * u4)) = U at h1 h2
  generalize v1 + W * (v2 + W * (v3 + W * v4)) = V at h2 h3
  rw [h3]
  calc
    r0 + W * (r1 + W * (r2 + W * (V + Av * b3)))
      = r0 + W * (r1 + W * ((r2 + W * V) + W * (Av * b3))) := by grind
    _ = r0 + W * (r1 + W * (U + Av * b2 + W * (Av * b3))) := by rw [h2]
    _ = r0 + W * ((r1 + W * U) + W * (Av * b2 + W * (Av * b3))) := by grind
    _ = r0 + W * (T + Av * b1 + W * (Av * b2 + W * (Av * b3))) := by rw [h1]
    _ = (r0 + W * T) + W * (Av * b1 + W * (Av * b2 + W * (Av * b3))) := by grind
    _ = Av * b0 + W * (Av * b1 + W * (Av * b2 + W * (Av * b3))) := by rw [h0]
    _ = Av * (b0 + W * (b1 + W * (b2 + W * b3))) := by grind

private theorem sqr4_poly (W a0 a1 a2 a3 : Nat) :
    W * (2 * (W * W * (a1 * a2) +
      (a0 * a1 + W * (a0 * a2 + W * (a0 * a3 + W * (a1 * a3 + W * (a2 * a3))))))) +
      (a0 * a0 + (W * W) * (a1 * a1 + (W * W) * (a2 * a2 + (W * W) * (a3 * a3)))) =
      (a0 + W * (a1 + W * (a2 + W * a3))) * (a0 + W * (a1 + W * (a2 + W * a3))) := by
  grind

private theorem sqr4_off_lt_pow384 (a0 a1 a2 a3 : Nat)
    (h0 : a0 < 2 ^ 64) (h1 : a1 < 2 ^ 64) (h2 : a2 < 2 ^ 64) (h3 : a3 < 2 ^ 64) :
    2 ^ 128 * (a1 * a2) +
      (a0 * a1 + 2 ^ 64 * (a0 * a2 + 2 ^ 64 * (a0 * a3 +
        2 ^ 64 * (a1 * a3 + 2 ^ 64 * (a2 * a3))))) < 2 ^ (64 * 6) := by
  have hm : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 →
      x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    fun hx hy => Nat.mul_le_mul (by omega) (by omega)
  have p01 := hm h0 h1
  have p02 := hm h0 h2
  have p03 := hm h0 h3
  have p12 := hm h1 h2
  have p13 := hm h1 h3
  have p23 := hm h2 h3
  have hpow : (2 : Nat) ^ (64 * 6) = 2 ^ 384 := congrArg (2 ^ ·) rfl
  rw [hpow]
  omega

/-! ## 2. Register-Level WP Proofs Refining `Fe64Math` Limb-for-Limb -/

/-- Exact refinement of `Fe64Math.mul4x4` by `mul4x4K`. -/
theorem mul4x4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ prod8, prod8.length = 8 →
      argVals prod8 = Fe64Math.mul4x4 (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) →
      wp Γ Q X (k prod8) m) :
    wp Γ Q X (mul4x4K a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold mul4x4K
  have hA := limbsArg4_lt a0 a1 a2 a3
  let pps0 : List (Arg Val i64 × Arg Val i64) := [(a0, b0), (a1, b0), (a2, b0), (a3, b0)]
  have h0_lt : limbsArg (([] : List (Arg Val i64)).take pps0.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps0).map fun p => p.1 * p.2) <
        2 ^ (64 * (pps0.length + 1)) := by
    dsimp only [pps0]; rw [eval_mulRow4]
    simpa [limbsArg] using mulRow4_lt_pow320 hA b0.val.isLt (by decide : 0 < 2 ^ 256)
  refine productScanK_limbsArg_spec [] pps0 (.imm 0#64) (.imm false) (.imm false) h0_lt _
    fun row0 t4 _ _ hlen0 heq0 => ?_
  obtain ⟨r0, t1, t2, t3, rfl⟩ := list4_arg_eq hlen0
  dsimp only [pps0] at heq0; rw [eval_mulRow4] at heq0
  let pps1 : List (Arg Val i64 × Arg Val i64) := [(a0, b1), (a1, b1), (a2, b1), (a3, b1)]
  have h1_lt : limbsArg ([t1, t2, t3, t4].take pps1.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps1).map fun p => p.1 * p.2) <
        2 ^ (64 * (pps1.length + 1)) := by
    dsimp only [pps1]; rw [eval_mulRow4]
    simpa [List.take] using mulRow4_lt_pow320 hA b1.val.isLt (limbsArg4_lt t1 t2 t3 t4)
  refine productScanK_limbsArg_spec [t1, t2, t3, t4] pps1 (.imm 0#64) (.imm false) (.imm false)
    h1_lt _ fun row1 u4 _ _ hlen1 heq1 => ?_
  obtain ⟨r1, u1, u2, u3, rfl⟩ := list4_arg_eq hlen1
  dsimp only [pps1] at heq1; rw [eval_mulRow4] at heq1
  let pps2 : List (Arg Val i64 × Arg Val i64) := [(a0, b2), (a1, b2), (a2, b2), (a3, b2)]
  have h2_lt : limbsArg ([u1, u2, u3, u4].take pps2.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps2).map fun p => p.1 * p.2) <
        2 ^ (64 * (pps2.length + 1)) := by
    dsimp only [pps2]; rw [eval_mulRow4]
    simpa [List.take] using mulRow4_lt_pow320 hA b2.val.isLt (limbsArg4_lt u1 u2 u3 u4)
  refine productScanK_limbsArg_spec [u1, u2, u3, u4] pps2 (.imm 0#64) (.imm false) (.imm false)
    h2_lt _ fun row2 v4 _ _ hlen2 heq2 => ?_
  obtain ⟨r2, v1, v2, v3, rfl⟩ := list4_arg_eq hlen2
  dsimp only [pps2] at heq2; rw [eval_mulRow4] at heq2
  let pps3 : List (Arg Val i64 × Arg Val i64) := [(a0, b3), (a1, b3), (a2, b3), (a3, b3)]
  have h3_lt : limbsArg ([v1, v2, v3, v4].take pps3.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps3).map fun p => p.1 * p.2) <
        2 ^ (64 * (pps3.length + 1)) := by
    dsimp only [pps3]; rw [eval_mulRow4]
    simpa [List.take] using mulRow4_lt_pow320 hA b3.val.isLt (limbsArg4_lt v1 v2 v3 v4)
  refine productScanK_limbsArg_spec [v1, v2, v3, v4] pps3 (.imm 0#64) (.imm false) (.imm false)
    h3_lt _ fun row3 r7 _ _ hlen3 heq3 => ?_
  obtain ⟨r3, r4, r5, r6, rfl⟩ := list4_arg_eq hlen3
  dsimp only [pps3] at heq3; rw [eval_mulRow4] at heq3
  have hprod : limbsArg [r0, r1, r2, r3, r4, r5, r6, r7] =
      limbsArg [a0, a1, a2, a3] * limbsArg [b0, b1, b2, b3] := by
    have hz : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.take,
      limbsArg_cons, limbsArg_nil, hz, hf, Nat.add_zero, Nat.zero_add, Nat.mul_zero]
      at heq0 heq1 heq2 heq3 ⊢
    exact mul4x4_poly _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq0 heq1 heq2 heq3
  have ⟨hm_limbs, hm_eval⟩ := Fe64Math.mul4x4_spec
    (fe64Limbs64_argVals (xs := [a0, a1, a2, a3]) rfl)
    (fe64Limbs64_argVals (xs := [b0, b1, b2, b3]) rfl)
  refine hk [r0, r1, r2, r3, r4, r5, r6, r7] rfl ?_
  apply Fe64Math.eq_of_limbs64_evalSat_eq
    (fe64Limbs64_argVals (xs := [r0, r1, r2, r3, r4, r5, r6, r7]) rfl) hm_limbs
  rw [evalSat_argVals, hm_eval, evalSat_argVals, evalSat_argVals, hprod]

/-- Exact refinement of `Fe64Math.sqr4` by `fe64Sqr4K`. -/
theorem fe64Sqr4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ prod8, prod8.length = 8 →
      argVals prod8 = Fe64Math.sqr4 (argVals [a0, a1, a2, a3]) →
      wp Γ Q X (k prod8) m) :
    wp Γ Q X (fe64Sqr4K a0 a1 a2 a3 k) m := by
  unfold fe64Sqr4K
  refine wp_umulw_mk a1 a2 _ fun l12 h12 h12eq => ?_
  let acc12 : List (Arg Val i64) := [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64]
  let pps : List (Arg Val i64 × Arg Val i64) :=
    [(a0, a1), (a0, a2), (a0, a3), (a1, a3), (a2, a3)]
  have h12_limbs : limbsArg acc12 = 2 ^ 128 * (a1.val.toNat * a2.val.toNat) := by
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
    dsimp only [acc12]
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hl : (Arg.var l12 : Arg Val i64).val.toNat = l12.toNat := rfl
    have hh : (Arg.var h12 : Arg Val i64).val.toNat = h12.toNat := rfl
    simp only [limbsArg_cons, limbsArg_nil, h0, hl, hh]
    rw [← hB2]
    generalize (2 : Nat) ^ 64 = W at h12eq ⊢
    have hpol : 0 + W * (0 + W * (l12.toNat + W * (h12.toNat + W * (0 + W * 0)))) =
        W * W * (h12.toNat * W + l12.toNat) := by grind
    rw [hpol, h12eq]
  have hoff_lt : limbsArg (acc12.take pps.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) < 2 ^ (64 * 6) := by
    have htake : acc12.take pps.length = acc12 := rfl
    rw [htake, h12_limbs]
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    dsimp only [pps]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil, WS.eval, WS.tl_bound64,
      hB, h0, hf, Nat.add_zero, Nat.mul_zero]
    exact sqr4_off_lt_pow384 _ _ _ _ a0.val.isLt a1.val.isLt a2.val.isLt a3.val.isLt
  refine productScanK_limbsArg_spec acc12 pps (.imm 0#64) (.imm false) (.imm false) hoff_lt _
    fun off5 o6 _ _ hlen5 hoff6_eq => ?_
  refine addK_spec (off5 ++ [o6]) (off5 ++ [o6]) _ fun dbl6 c6 hdbl_len hdbl_eq => ?_
  dsimp only [wp, Op.wp, OpCode.wp, vals]
  have hdbl_val : limbsArg (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)]) =
      2 * limbsArg (off5 ++ [o6]) := by
    have hlen6 : (off5 ++ [o6]).length = 6 := by simp [hlen5, pps]
    have hadd := WS.add'_correct WS.bound64_pos (argVals (off5 ++ [o6])) (argVals (off5 ++ [o6]))
      0 (Nat.le_refl _)
    rw [hdbl_eq, argVals_length, hlen6] at hadd
    obtain ⟨hlo_d, hco_d⟩ := Prod.mk.inj hadd
    rw [← eval_argVals, argVals_append, WS.eval_app, argVals_length, hdbl_len, hlen6,
      WS.skipn_bound64, hlo_d, WS.eval_encode WS.bound64_pos]
    simp only [argVals_cons, argVals_nil, WS.eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    have hc6_nat : (Arg.var (BitVec.ofNat 64 c6.val.toNat) : Arg Val (.bits 64)).val.toNat =
        c6.val.toNat := by cases c6.val <;> decide
    rw [hc6_nat, hco_d, Nat.zero_add, Nat.mod_add_div, eval_argVals]; omega
  apply addDiagonalK_spec
  intro s8 co hs8_len hs8_eq
  have hs8_eq_val : limbsArg s8 = limbsArg [a0, a1, a2, a3] * limbsArg [a0, a1, a2, a3] := by
    have hpos64 : (0 : Nat) < 2 ^ 64 := Nat.pow_pos (by decide)
    have hdiag := WS.addDiagonal_correct (B := 2 ^ 64) hpos64
      (argVals (.imm 0#64 :: (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)])))
      (argVals [a0, a1, a2, a3]) 0
    have hbd64 : (fun _ : Nat => (2 : Nat) ^ 64) = WS.bound64 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    rw [hf] at hs8_eq
    rw [hs8_eq] at hdiag
    obtain ⟨hs_enc, _⟩ := Prod.mk.inj hdiag
    have htake8 : (argVals (.imm 0#64 ::
        (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)]))).take 8 =
        argVals (.imm 0#64 :: (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)])) :=
      List.take_of_length_le (by simp [hdbl_len, hlen5, pps])
    have hlen4 : (argVals [a0, a1, a2, a3]).length = 4 := rfl
    rw [hlen4, htake8, hbd64, eval_argVals] at hs_enc
    have hsum_eq :
        0 + limbsArg (.imm 0#64 :: (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)])) +
          WS.eval WS.bound64 (WS.diagonal (2 ^ 64)
            ((argVals [a0, a1, a2, a3]).map fun x => (x, x))) =
        limbsArg [a0, a1, a2, a3] * limbsArg [a0, a1, a2, a3] := by
      have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
      have hcons0 : limbsArg (.imm 0#64 :: (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)])) =
          2 ^ 64 * limbsArg (dbl6 ++ [.var (BitVec.ofNat 64 c6.val.toNat)]) := by
        simp [limbsArg_cons]
      rw [Nat.zero_add, hcons0, hdbl_val, hoff6_eq, ← hbd64, WS.eval_diagonal hpos64]
      have htake5 : acc12.take pps.length = acc12 := rfl
      rw [htake5, h12_limbs]
      have hf0 : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
      have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by rw [← Nat.pow_add]
      dsimp only [pps]
      simp only [argVals_cons, argVals_nil, pairVals_cons, pairVals_nil,
        List.map_cons, List.map_nil, WS.eval, h0, hf0,
        limbsArg_cons, limbsArg_nil, Nat.add_zero, Nat.mul_zero]
      rw [← hB2]
      exact sqr4_poly (2 ^ 64) a0.val.toNat a1.val.toNat a2.val.toNat a3.val.toNat
    have hlt512 : limbsArg [a0, a1, a2, a3] * limbsArg [a0, a1, a2, a3] <
        WS.weight WS.bound64 (2 * 4) := by
      rw [WS.weight_bound64]
      have hA := limbsArg4_lt a0 a1 a2 a3
      have hpow : (2 : Nat) ^ (64 * (2 * 4)) = 2 ^ 256 * 2 ^ 256 := by rw [← Nat.pow_add]
      rw [hpow]
      exact Nat.mul_lt_mul_of_lt_of_lt hA hA
    rw [← eval_argVals, hs_enc, WS.eval_encode WS.bound64_pos, hsum_eq, Nat.mod_eq_of_lt hlt512]
  have ⟨hs_limbs, hs_eval, _⟩ := Fe64Math.sqr4_spec
    (fe64Limbs64_argVals (xs := [a0, a1, a2, a3]) rfl)
  refine hk s8 hs8_len ?_
  apply Fe64Math.eq_of_limbs64_evalSat_eq (fe64Limbs64_argVals hs8_len) hs_limbs
  rw [evalSat_argVals, hs_eval, evalSat_argVals, hs8_eq_val]

/-- Exact refinement of `Fe64Math.solinasFold8` by `solinasFold8K`. -/
theorem solinasFold8K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (t0 t1 t2 t3 t4 t5 t6 t7 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ out4, out4.length = 4 →
      argVals out4 = Fe64Math.solinasFold8 (argVals [t0, t1, t2, t3, t4, t5, t6, t7]) →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (solinasFold8K t0 t1 t2 t3 t4 t5 t6 t7 k) m := by
  unfold solinasFold8K
  let pps : List (Arg Val i64 × Arg Val i64) :=
    [(.imm c25519FoldBV, t4), (.imm c25519FoldBV, t5),
     (.imm c25519FoldBV, t6), (.imm c25519FoldBV, t7)]
  have hpps_ev : WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) =
      38 * limbsArg [t4, t5, t6, t7] := by
    have h38 : (Arg.imm c25519FoldBV : Arg Val i64).val.toNat = 38 := by decide
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    dsimp only [pps]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil, WS.eval, WS.tl_bound64,
      hB, h38, limbsArg_cons, limbsArg_nil]
    generalize (2 : Nat) ^ 64 = W
    grind
  have h1_lt : limbsArg ([t0, t1, t2, t3].take pps.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) < 2 ^ (64 * 5) := by
    rw [hpps_ev]
    have hlo := limbsArg4_lt t0 t1 t2 t3
    have hhi := limbsArg4_lt t4 t5 t6 t7
    have hcap : 2 ^ 256 + 38 * 2 ^ 256 ≤ 2 ^ (64 * 5) := by decide
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    change limbsArg [t0, t1, t2, t3] + 0 + 0 + 0 + 38 * limbsArg [t4, t5, t6, t7] < 2 ^ (64 * 5)
    omega
  refine productScanK_limbsArg_spec [t0, t1, t2, t3] pps (.imm 0#64) (.imm false) (.imm false)
    h1_lt _ fun u4s uTop _ _ huLen hs1_ir => ?_
  obtain ⟨u0, u1, u2, u3, rfl⟩ := list4_arg_eq huLen
  rw [hpps_ev] at hs1_ir
  have ht_limbs : Fe64Math.Limbs64 8 (argVals [t0, t1, t2, t3, t4, t5, t6, t7]) :=
    fe64Limbs64_argVals rfl
  rcases hst1 : Fe64Math.solinasFold8Step1 (argVals [t0, t1, t2, t3, t4, t5, t6, t7])
    with ⟨uM, u4M⟩
  have hs1_m := Fe64Math.solinasFold8Step1_spec ht_limbs
  rw [hst1] at hs1_m
  rcases hs1_m with ⟨huM_limbs, hu4M_le, huM_eq⟩
  dsimp only at huM_limbs hu4M_le huM_eq
  have htake4 : (argVals [t0, t1, t2, t3, t4, t5, t6, t7]).take 4 = argVals [t0, t1, t2, t3] := rfl
  have hdrop4 : (argVals [t0, t1, t2, t3, t4, t5, t6, t7]).drop 4 = argVals [t4, t5, t6, t7] := rfl
  rw [htake4, hdrop4] at huM_eq
  have h5_eq : Fe64Math.evalSat (argVals [u0, u1, u2, u3, uTop]) =
      Fe64Math.evalSat (uM ++ [u4M]) := by
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    have hsplit : Fe64Math.evalSat (uM ++ [u4M]) = Fe64Math.evalSat uM + 2 ^ 256 * u4M := by
      obtain ⟨m0, m1, m2, m3, rfl, _⟩ := Fe64Math.limbs64_4_unpack huM_limbs
      have hB4 : (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256 := by decide
      simp only [List.cons_append, List.nil_append, Fe64Math.evalSat, Nat.mul_zero, Nat.add_zero]
      rw [← hB4]; generalize (2 : Nat) ^ 64 = W; grind
    rw [evalSat_argVals, hsplit, huM_eq, evalSat_argVals, evalSat_argVals]
    have htk : [t0, t1, t2, t3].take pps.length = [t0, t1, t2, t3] := rfl
    rw [htk] at hs1_ir
    simpa [List.cons_append, List.nil_append, h0, hf] using hs1_ir
  have huM5_limbs : Fe64Math.Limbs64 5 (uM ++ [u4M]) := by
    refine ⟨by rw [List.length_append, huM_limbs.1]; rfl, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact huM_limbs.2 x h1
    · simp only [List.mem_singleton] at h2; subst h2; omega
  have hu_all := Fe64Math.eq_of_limbs64_evalSat_eq
    (fe64Limbs64_argVals (xs := [u0, u1, u2, u3, uTop]) rfl) huM5_limbs h5_eq
  have hu4s_eq : argVals [u0, u1, u2, u3] = uM := by
    have := congrArg (List.take 4) hu_all
    simpa [List.take_append_of_le_length (Nat.le_of_eq huM_limbs.1.symm),
      List.take_of_length_le (Nat.le_of_eq huM_limbs.1)] using this
  have huTop_nat : uTop.val.toNat = u4M := by
    have := congrArg (fun l => l.getD 4 0) hu_all
    obtain ⟨m0, m1, m2, m3, rfl, _⟩ := Fe64Math.limbs64_4_unpack huM_limbs
    simpa using this
  -- Step 2: `f0 = uTop * 38`
  dsimp only [i64]
  t_wp_unfold
  let f0 : BitVec 64 := uTop.val * c25519FoldBV
  have hf0_nat : f0.toNat = 38 * u4M := by
    have h38 : c25519FoldBV.toNat = 38 := by decide
    have hlt : u4M * 38 < 2 ^ 64 := by omega
    simp only [f0, BitVec.toNat_mul, huTop_nat, h38, Nat.mod_eq_of_lt hlt, Nat.mul_comm]
  refine addK_spec [u0, u1, u2, u3] [.var f0, .imm 0#64, .imm 0#64, .imm 0#64] _
    fun v4s c3 hvLen hvAdd => ?_
  obtain ⟨v0, v1, v2, v3, rfl⟩ := list4_arg_eq hvLen
  have hsc_eq : Fe64Math.addScalar4 uM (38 * u4M) = (argVals [v0, v1, v2, v3], c3.val.toNat) := by
    obtain ⟨m0, m1, m2, m3, rfl, _⟩ := Fe64Math.limbs64_4_unpack huM_limbs
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf0v : (Arg.var f0 : Arg Val i64).val.toNat = 38 * u4M := hf0_nat
    rw [hu4s_eq] at hvAdd
    simp only [argVals_cons, argVals_nil, h0, hf0v] at hvAdd
    change Fe64Math.add4 [m0, m1, m2, m3] [38 * u4M, 0, 0, 0] = _
    rw [← wsAdd4_eq_fe64Add4]
    exact hvAdd
  -- Step 3: branchless select & final `+ corr` on limb 0
  t_wp_unfold
  let corr : BitVec 64 := if c3.val then c25519FoldBV else 0#64
  have hcorr_nat : corr.toNat = Fe64Math.select64 c3.val.toNat 0 38 := by
    dsimp only [corr]; cases c3.val <;> decide
  have hw0_no_ovf : v0.val.toNat + corr.toNat < 2 ^ 64 := by
    rw [hcorr_nat]
    cases hc : c3.val
    · have := v0.val.isLt; simp [Fe64Math.select64]; omega
    · have hlt := Fe64Math.addScalar4_carry1_limb0_lt huM_limbs (by omega : 38 * u4M < 2 ^ 64)
        (by rw [hsc_eq]; simp [hc])
      rw [hsc_eq] at hlt
      dsimp only [Fe64Math.limb, argVals, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD] at hlt
      simp only [Bool.toNat_true, Fe64Math.select64, Nat.one_ne_zero, ↓reduceIte]
      omega
  refine hk [.var (v0.val + corr), v1, v2, v3] rfl ?_
  unfold Fe64Math.solinasFold8 Fe64Math.solinasFold8Step2
  rw [hst1]
  dsimp only [Fe64Math.c25519Fold]
  have hms : Fe64Math.mulSplit64 38 u4M = (38 * u4M, 0) := by
    dsimp only [Fe64Math.mulSplit64]
    rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hms]
  dsimp only
  rw [hsc_eq]
  have hv0_var : (Arg.var (v0.val + corr) : Arg Val i64).val = v0.val + corr := rfl
  dsimp only [Fe64Math.limb, argVals, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, Fe64Math.addCarry64]
  rw [hv0_var, ← hcorr_nat, Nat.zero_add, BitVec.toNat_add, Nat.mod_eq_of_lt hw0_no_ovf]

/-- Exact refinement of `Fe64Math.fe64_mul` by `fe64MulCoreK`. -/
theorem fe64MulCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ out4, out4.length = 4 →
      argVals out4 = Fe64Math.fe64_mul (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (fe64MulCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold fe64MulCoreK
  refine mul4x4K_spec a0 a1 a2 a3 b0 b1 b2 b3 _ fun prod8 hlen hprod => ?_
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := list8_arg_eq hlen
  refine solinasFold8K_spec t0 t1 t2 t3 t4 t5 t6 t7 _ fun out4 hoLen hoEq => ?_
  exact hk out4 hoLen (by unfold Fe64Math.fe64_mul; rw [← hprod, hoEq])

/-- Exact refinement of `Fe64Math.fe64_sqr` by `fe64SqrCoreK`. -/
theorem fe64SqrCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ out4, out4.length = 4 →
      argVals out4 = Fe64Math.fe64_sqr (argVals [a0, a1, a2, a3]) →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (fe64SqrCoreK a0 a1 a2 a3 k) m := by
  unfold fe64SqrCoreK
  refine fe64Sqr4K_spec a0 a1 a2 a3 _ fun prod8 hlen hprod => ?_
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := list8_arg_eq hlen
  refine solinasFold8K_spec t0 t1 t2 t3 t4 t5 t6 t7 _ fun out4 hoLen hoEq => ?_
  exact hk out4 hoLen (by unfold Fe64Math.fe64_sqr; rw [← hprod, hoEq])

/-- Exact refinement of `Fe64Math.fe64_add` by `fe64AddCoreK`. -/
theorem fe64AddCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ out4, out4.length = 4 →
      argVals out4 = Fe64Math.fe64_add (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (fe64AddCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold fe64AddCoreK
  refine addK_spec [a0, a1, a2, a3] [b0, b1, b2, b3] _ fun s4 c hsLen hsAdd => ?_
  obtain ⟨s0, s1, s2, s3, rfl⟩ := list4_arg_eq hsLen
  have hadd4 : Fe64Math.add4 (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) =
      (argVals [s0, s1, s2, s3], c.val.toNat) := by
    rw [← hsAdd]; rfl
  dsimp only [i64]; t_wp_unfold
  let k1 : BitVec 64 := if c.val then c25519FoldBV else 0#64
  have hk1_nat : k1.toNat = Fe64Math.select64 c.val.toNat 0 38 := by
    dsimp only [k1]; cases c.val <;> decide
  refine addK_spec [s0, s1, s2, s3] [.var k1, .imm 0#64, .imm 0#64, .imm 0#64] _
    fun t4 c' htLen htAdd => ?_
  obtain ⟨t0, t1, t2, t3, rfl⟩ := list4_arg_eq htLen
  have hsc4 : Fe64Math.addScalar4 (argVals [s0, s1, s2, s3]) k1.toNat =
      (argVals [t0, t1, t2, t3], c'.val.toNat) := by
    have harg : argVals [.var k1, .imm 0#64, .imm 0#64, .imm 0#64] = [k1.toNat, 0, 0, 0] := rfl
    rw [harg] at htAdd
    rw [← htAdd]; rfl
  t_wp_unfold
  let k2 : BitVec 64 := if c'.val then c25519FoldBV else 0#64
  have hk2_nat : k2.toNat = Fe64Math.select64 c'.val.toNat 0 38 := by
    dsimp only [k2]; cases c'.val <;> decide
  have hr0_lt : t0.val.toNat + k2.toNat < 2 ^ 64 := by
    rw [hk2_nat]
    cases hc' : c'.val
    · have := t0.val.isLt; simp [Fe64Math.select64]; omega
    · have hlt := Fe64Math.addScalar4_carry1_limb0_lt (fe64Limbs64_argVals rfl) k1.isLt
        (by rw [hsc4]; simp [hc'])
      rw [hsc4] at hlt
      dsimp only [Fe64Math.limb, argVals, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD] at hlt
      have hk1_le : k1.toNat ≤ 38 := by dsimp only [k1]; cases c.val <;> decide
      simp only [Bool.toNat_true, Fe64Math.select64, Nat.one_ne_zero, ↓reduceIte]
      omega
  refine hk [.var (t0.val + k2), t1, t2, t3] rfl ?_
  unfold Fe64Math.fe64_add
  rw [hadd4]
  dsimp only [Fe64Math.c25519Fold]
  rw [← hk1_nat, hsc4]
  dsimp only
  rw [← hk2_nat]
  have ht0_var : (Arg.var (t0.val + k2) : Arg Val i64).val = t0.val + k2 := rfl
  dsimp only [Fe64Math.limb, argVals, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, Fe64Math.addCarry64]
  rw [ht0_var, Nat.zero_add, BitVec.toNat_add, Nat.mod_eq_of_lt hr0_lt]

/-- Exact refinement of `Fe64Math.fe64_sub` by `fe64SubCoreK`. -/
theorem fe64SubCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ out4, out4.length = 4 →
      argVals out4 = Fe64Math.fe64_sub (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (fe64SubCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold fe64SubCoreK
  refine subBorrowK_spec [a0, a1, a2, a3] [b0, b1, b2, b3] (.imm false) _
    fun d4 bw hdLen hdSub => ?_
  obtain ⟨d0, d1, d2, d3, rfl⟩ := list4_arg_eq hdLen
  have hsub4 : Fe64Math.sub4 (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) =
      (argVals [d0, d1, d2, d3], bw.val.toNat) := by
    have heq := wsSubBorrow4_eq_fe64Sub4 a0.val.toNat a1.val.toNat a2.val.toNat a3.val.toNat
      b0.val.toNat b1.val.toNat b2.val.toNat b3.val.toNat
    have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
    rw [hf] at hdSub
    dsimp only [argVals, List.map] at hdSub ⊢
    rw [hdSub] at heq
    exact heq.symm
  dsimp only [i64]; t_wp_unfold
  let k1 : BitVec 64 := if bw.val then c25519FoldBV else 0#64
  have hk1_nat : k1.toNat = Fe64Math.select64 bw.val.toNat 0 38 := by
    dsimp only [k1]; cases bw.val <;> decide
  refine subBorrowK_spec [d0, d1, d2, d3] [.var k1, .imm 0#64, .imm 0#64, .imm 0#64] (.imm false) _
    fun e4 bw' heLen heSub => ?_
  obtain ⟨e0, e1, e2, e3, rfl⟩ := list4_arg_eq heLen
  have hsc4 : Fe64Math.subScalar4 (argVals [d0, d1, d2, d3]) k1.toNat =
      (argVals [e0, e1, e2, e3], bw'.val.toNat) := by
    have heq := wsSubBorrow4_eq_fe64Sub4 d0.val.toNat d1.val.toNat d2.val.toNat d3.val.toNat
      k1.toNat 0 0 0
    have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hk1v : (Arg.var k1 : Arg Val i64).val.toNat = k1.toNat := rfl
    rw [hf] at heSub
    simp only [argVals_cons, argVals_nil, h0, hk1v] at heSub
    rw [heSub] at heq
    exact heq.symm
  t_wp_unfold
  let k2 : BitVec 64 := if bw'.val then c25519FoldBV else 0#64
  have hk2_nat : k2.toNat = Fe64Math.select64 bw'.val.toNat 0 38 := by
    dsimp only [k2]; cases bw'.val <;> decide
  have hk2_le : k2.toNat ≤ e0.val.toNat := by
    rw [hk2_nat]
    cases hbw' : bw'.val
    · simp [Fe64Math.select64]
    · have hge := Fe64Math.subScalar4_borrow1_limb0_ge (fe64Limbs64_argVals rfl) k1.isLt
        (by rw [hsc4]; simp [hbw'])
      rw [hsc4] at hge
      dsimp only [Fe64Math.limb, argVals, List.map, List.getD, List.getElem?_cons_zero,
        Option.getD] at hge
      have hk1_le : k1.toNat ≤ 38 := by dsimp only [k1]; cases bw.val <;> decide
      simp only [Bool.toNat_true, Fe64Math.select64, Nat.one_ne_zero, ↓reduceIte]
      omega
  refine hk [.var (e0.val - k2), e1, e2, e3] rfl ?_
  unfold Fe64Math.fe64_sub
  rw [hsub4]
  dsimp only [Fe64Math.c25519Fold]
  rw [← hk1_nat, hsc4]
  dsimp only
  rw [← hk2_nat]
  have he0_var : (Arg.var (e0.val - k2) : Arg Val i64).val = e0.val - k2 := rfl
  dsimp only [Fe64Math.limb, argVals, List.map, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD, Fe64Math.subBorrow64]
  rw [he0_var, Nat.add_zero]
  simp only [hk2_le, ↓reduceIte, BitVec.toNat_sub_of_le hk2_le]

/-! ## 3. Four-Layout Aliasing Correctness & `ModuleOk` -/

private theorem load4K_of_loadVal {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {xs : List (BitVec 64)}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs}
    (hlen : xs.length = 4)
    (hload : ∀ (i : Nat) (hi : i < 4),
      loadVal m i64 (p + BitVec.ofNat 64 (8 * i)) = some (xs[i]'(hlen ▸ hi)))
    (hk : ∀ x0 x1 x2 x3, xs = [x0, x1, x2, x3] → wp Γ Q X (k x0 x1 x2 x3) m) :
    wp Γ Q X (load4K p k) m := by
  obtain ⟨x0, x1, x2, x3, rfl⟩ := list4_bv_eq hlen
  unfold load4K; wp_unfold
  exact ⟨x0, by simpa using hload 0 (by decide),
    x1, by simpa using hload 1 (by decide),
    x2, by simpa using hload 2 (by decide),
    x3, by simpa using hload 3 (by decide),
    hk x0 x1 x2 x3 rfl⟩

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `fe64_mul`. -/
theorem fe64_mul_correct (Γ : Env) :
    ∀ args m Q X, fe64MulSpec args m Q X → Func.spec Γ fe64Mul args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 _ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, fe64Mul]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
    subst hB
    refine fe64MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var b0) (.var b1) (.var b2) (.var b3) _ fun zs hzLen hzEq => ?_
    refine storeArgsK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    let rs := zs.map Arg.val
    have hbv : bvVals rs = Fe64Math.fe64_mul (bvVals [a0, a1, a2, a3]) (bvVals [b0, b1, b2, b3]) :=
      (bvVals_map_argVal zs).trans hzEq
    have hmod := (Fe64Math.fe64_mul_correct
      (fe64Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)
      (fe64Limbs64_bvVals (xs := [b0, b1, b2, b3]) rfl)).2
    rw [← hbv, evalSat_bvVals, evalSat_bvVals, evalSat_bvVals] at hmod
    exact hQ rs m' (by simp [rs, hzLen]) ⟨hbv, hmod⟩ hm'

/-- Two-layout aliasing correctness (`disjoint ∨ out=a`) for `fe64_sqr`. -/
theorem fe64_sqr_correct (Γ : Env) :
    ∀ args m Q X, fe64SqrSpec args m Q X → Func.spec Γ fe64Sqr args m Q X :=
  unaryAllLayouts_prove fun out pa as out0 Rout m Q X has hout0 _ hloadA hm hQ => by
    dsimp only [Func.wp, fe64Sqr]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine fe64SqrCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3) _ fun zs hzLen hzEq => ?_
    refine storeArgsK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    let rs := zs.map Arg.val
    have hbv : bvVals rs = Fe64Math.fe64_sqr (bvVals [a0, a1, a2, a3]) :=
      (bvVals_map_argVal zs).trans hzEq
    have hmul := Fe64Math.fe64_sqr_eq_mul (fe64Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)
    have hmod := (Fe64Math.fe64_sqr_correct (fe64Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)).2
    rw [← hbv, evalSat_bvVals, evalSat_bvVals] at hmod
    exact hQ rs m' (by simp [rs, hzLen]) ⟨hbv, hbv.trans hmul, hmod⟩ hm'

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `fe64_add`. -/
theorem fe64_add_correct (Γ : Env) :
    ∀ args m Q X, fe64AddSpec args m Q X → Func.spec Γ fe64Add args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 _ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, fe64Add]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
    subst hB
    refine fe64AddCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var b0) (.var b1) (.var b2) (.var b3) _ fun zs hzLen hzEq => ?_
    refine storeArgsK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    let rs := zs.map Arg.val
    have hbv : bvVals rs = Fe64Math.fe64_add (bvVals [a0, a1, a2, a3]) (bvVals [b0, b1, b2, b3]) :=
      (bvVals_map_argVal zs).trans hzEq
    have hmod := (Fe64Math.fe64_add_correct
      (fe64Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)
      (fe64Limbs64_bvVals (xs := [b0, b1, b2, b3]) rfl)).2
    rw [← hbv, evalSat_bvVals, evalSat_bvVals, evalSat_bvVals] at hmod
    exact hQ rs m' (by simp [rs, hzLen]) ⟨hbv, hmod⟩ hm'

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `fe64_sub`. -/
theorem fe64_sub_correct (Γ : Env) :
    ∀ args m Q X, fe64SubSpec args m Q X → Func.spec Γ fe64Sub args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 _ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, fe64Sub]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
    subst hB
    refine fe64SubCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var b0) (.var b1) (.var b2) (.var b3) _ fun zs hzLen hzEq => ?_
    refine storeArgsK_spec (by omega) hm fun m' hm' => ?_
    wp_unfold
    let rs := zs.map Arg.val
    have hbv : bvVals rs = Fe64Math.fe64_sub (bvVals [a0, a1, a2, a3]) (bvVals [b0, b1, b2, b3]) :=
      (bvVals_map_argVal zs).trans hzEq
    have hmod := (Fe64Math.fe64_sub_correct
      (fe64Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)
      (fe64Limbs64_bvVals (xs := [b0, b1, b2, b3]) rfl)).2
    rw [← hbv, evalSat_bvVals, evalSat_bvVals, evalSat_bvVals] at hmod
    exact hQ rs m' (by simp [rs, hzLen]) ⟨hbv, hmod.1, hmod.2⟩ hm'

theorem fe64Mul_wf : Func.Wf fe64Mul := by t_wf_reify
theorem fe64Sqr_wf : Func.Wf fe64Sqr := by t_wf_reify
theorem fe64Add_wf : Func.Wf fe64Add := by t_wf_reify
theorem fe64Sub_wf : Func.Wf fe64Sub := by t_wf_reify
theorem fe64Module_checkAcyclic : fe64Module.checkAcyclic = true := by rfl

/-- Closed `ModuleOk` proof for `fe64Module` (`<= std3`). -/
theorem fe64_moduleOk : ModuleOk fe64Env fe64Module :=
  Module.moduleOk_of_checkAcyclic fe64Module_checkAcyclic
    (fun f hf => by
      simp only [fe64Module, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact fe64Mul_wf
      · exact fe64Sqr_wf
      · exact fe64Add_wf
      · exact fe64Sub_wf)
    (fun f hf => by
      simp only [fe64Module, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact fe64_mul_correct fe64Env
      · exact fe64_sqr_correct fe64Env
      · exact fe64_add_correct fe64Env
      · exact fe64_sub_correct fe64Env)

/-! ## 4. DOIT Constant-Time Proofs (`fnIsDoitSafe` & `Func.IsCT`) -/

theorem fe64Mul_doitSafe : fnIsDoitSafe fe64MulFn = true := by t_kernel_rfl
theorem fe64Sqr_doitSafe : fnIsDoitSafe fe64SqrFn = true := by t_kernel_rfl
theorem fe64Add_doitSafe : fnIsDoitSafe fe64AddFn = true := by t_kernel_rfl
theorem fe64Sub_doitSafe : fnIsDoitSafe fe64SubFn = true := by t_kernel_rfl

private theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (array64 p [x0, x1, x2, x3] ⋆ R) m)
    (hk : wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ fe64Load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  unfold load4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, Arg.val, lift2]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, trivial,
    x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, trivial,
    x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, trivial,
    x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, ?_⟩
  change wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m _
  simpa [fe64Load4Leak, List.append_assoc] using hk

private theorem storeArgs4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {old : List (BitVec 64)} {zs : List (Arg Val i64)} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hold : old.length = 4) (hzs : zs.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', wpGen ObsSem.ct Γ Q X k m' (tr ++ fe64Store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (storeArgsK p zs k) m tr := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hold
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_arg_eq hzs
  obtain ⟨h0, hm⟩ := store_array64 z0.val (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 z1.val (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 z2.val (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 z3.val (i := 3) (by simp) hm
  dsimp only [storeArgsK, storeArgsFromK]
  refine ⟨h0, rfl, h1, rfl, h2, rfl, h3, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [lift2, fe64Store4Leak, List.append_assoc] using hk _

private theorem solinasFold8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (t0 t1 t2 t3 t4 t5 t6 t7 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (solinasFold8K t0 t1 t2 t3 t4 t5 t6 t7 k) m tr := by
  unfold solinasFold8K
  refine productScanK_len_ct _ _ _ _ _ _ fun u4s uTop _ _ huLen => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true]
  refine ⟨rfl, addK_len_ct _ _ _ fun v4s c3 hvLen => ?_⟩
  obtain ⟨v0, v1, v2, v3, rfl⟩ := list4_arg_eq (by rw [hvLen, huLen]; rfl)
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true]
  exact ⟨rfl, rfl, hk _ rfl⟩

private theorem fe64MulCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (fe64MulCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold fe64MulCoreK mul4x4K
  refine productScanK_len_ct _ _ _ _ _ _ fun r0s t4 _ _ h0 => ?_
  obtain ⟨r0, t1, t2, t3, rfl⟩ := list4_arg_eq h0
  refine productScanK_len_ct _ _ _ _ _ _ fun r1s u4 _ _ h1 => ?_
  obtain ⟨r1, u1, u2, u3, rfl⟩ := list4_arg_eq h1
  refine productScanK_len_ct _ _ _ _ _ _ fun r2s v4 _ _ h2 => ?_
  obtain ⟨r2, v1, v2, v3, rfl⟩ := list4_arg_eq h2
  refine productScanK_len_ct _ _ _ _ _ _ fun r3s r7 _ _ h3 => ?_
  obtain ⟨r3, r4, r5, r6, rfl⟩ := list4_arg_eq h3
  exact solinasFold8K_ct _ _ _ _ _ _ _ _ k hk

private theorem fe64SqrCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (fe64SqrCoreK a0 a1 a2 a3 k) m tr := by
  unfold fe64SqrCoreK fe64Sqr4K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, productScanK_len_ct _ _ _ _ _ _ fun off5 o6 _ _ _ => ?_⟩
  refine addK_ct _ _ _ fun dbl6 c6 => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, addDiagonalK_len_ct _ _ _ _ fun s8 _ hs8 => ?_⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := list8_arg_eq hs8
  exact solinasFold8K_ct _ _ _ _ _ _ _ _ k hk

private theorem fe64AddCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (fe64AddCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold fe64AddCoreK
  refine addK_len_ct _ _ _ fun s4 c hs => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
  refine ⟨rfl, addK_len_ct _ _ _ fun t4 c' ht => ?_⟩
  obtain ⟨t0, t1, t2, t3, rfl⟩ := list4_arg_eq (by rw [ht, hs]; rfl)
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
  exact ⟨rfl, rfl, hk _ rfl⟩

private theorem fe64SubCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : List (Arg Val i64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (fe64SubCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold fe64SubCoreK
  refine subBorrowK_len_ct _ _ _ _ fun d4 bw hd => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
  refine ⟨rfl, subBorrowK_len_ct _ _ _ _ fun e4 bw' he => ?_⟩
  obtain ⟨e0, e1, e2, e3, rfl⟩ := list4_arg_eq (by rw [he, hd]; rfl)
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat, Bool.not_false]
  exact ⟨rfl, rfl, hk _ rfl⟩

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `fe64_mul`. -/
theorem fe64Mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Fe64BinSec)
      Γ fe64Mul
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      fe64BinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, fe64Mul]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine fe64MulCoreK_ct _ _ _ _ _ _ _ _ _ fun zs hzs => ?_
  refine storeArgs4K_ct hout hzs (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun _ => ?_
  dsimp only [wpGen, fe64BinLeak]; simp only [List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `fe64_sqr`. -/
theorem fe64Sqr_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := Fe64UnarySec)
      Γ fe64Sqr
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2 sec.as ⋆ sec.R) sec.m)
      fe64UnaryLeak := by
  rintro ⟨out, pa⟩ ⟨as, out0, R, m⟩ tr₀ ⟨has, hout, hm⟩
  dsimp only at has hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, fe64Sqr]
  refine load4K_ct (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine fe64SqrCoreK_ct _ _ _ _ _ fun zs hzs => ?_
  refine storeArgs4K_ct hout hzs (R := array64 pa _ ⋆ R) (sep_ac hm) fun _ => ?_
  dsimp only [wpGen, fe64UnaryLeak]; simp only [List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `fe64_add`. -/
theorem fe64Add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Fe64BinSec)
      Γ fe64Add
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      fe64BinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, fe64Add]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine fe64AddCoreK_ct _ _ _ _ _ _ _ _ _ fun zs hzs => ?_
  refine storeArgs4K_ct hout hzs (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun _ => ?_
  dsimp only [wpGen, fe64BinLeak]; simp only [List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `fe64_sub`. -/
theorem fe64Sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Fe64BinSec)
      Γ fe64Sub
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      fe64BinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, fe64Sub]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine fe64SubCoreK_ct _ _ _ _ _ _ _ _ _ fun zs hzs => ?_
  refine storeArgs4K_ct hout hzs (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun _ => ?_
  dsimp only [wpGen, fe64BinLeak]; simp only [List.append_assoc]

end

end LeanQbe.T.Examples.FiatCrypto.Curve25519
