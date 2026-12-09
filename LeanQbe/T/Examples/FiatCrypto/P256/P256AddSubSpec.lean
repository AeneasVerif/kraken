module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatKSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSub
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Arith

/-!
# Functional Correctness, Aliasing, `ModuleOk`, & DOIT CT for P-256 Add/Sub/Opp/Select
(`FiatCrypto.P256.P256AddSubSpec`)

Proves end-to-end `<= std3` verification for all four saturated `4×64` NIST P-256 kernels
(`p256_add`, `p256_sub`, `p256_opp`, `p256_selectznz`):
1. Limb-exact refinement of `P256AddSubMath.p256_{add,sub,opp}` and `P256AddSubMath.select4`,
   canonical `< p256` bounds, and exact modular arithmetic across all 4 binary / 2 unary /
   4 `selectznz` pointer-aliasing layouts (`Spec.or`).
2. Parametric `Func.Wf` and closed `p256AddSub_moduleOk : ModuleOk p256AddSubEnv p256AddSubModule`.
3. Static `fnIsDoitSafe = true` (`by t_kernel_rfl`) and semantic `Func.IsCT` (`ObsSem.ct`)
   constant-time contracts (including secret `cond` for `p256_selectznz`!).
-/

set_option autoImplicit false
set_option exponentiation.threshold 512

namespace LeanQbe.T.Examples.FiatCrypto.P256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Sat

@[expose] public section

/-- Postcondition relation for `p256_add`: limb-exact with `P256AddSubMath.p256_add`,
canonical `< p256`, and exact `(a + b) % p256`. -/
def p256AddRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P256AddSubMath.p256_add (bvVals as) (bvVals bs) ∧
  limbsVal rs = (limbsVal as + limbsVal bs) % P256AddSubMath.p256 ∧
  limbsVal rs < P256AddSubMath.p256

/-- Postcondition relation for `p256_sub`: limb-exact with `P256AddSubMath.p256_sub`,
canonical `< p256`, and exact `(a - b) mod p256`. -/
def p256SubRel (as bs rs : List (BitVec 64)) : Prop :=
  bvVals rs = P256AddSubMath.p256_sub (bvVals as) (bvVals bs) ∧
  (limbsVal rs : Int) = ((limbsVal as : Int) - (limbsVal bs : Int)) % (P256AddSubMath.p256 : Int) ∧
  limbsVal rs < P256AddSubMath.p256

/-- Postcondition relation for `p256_opp`: limb-exact with `P256AddSubMath.p256_opp` (and
`p256_opp_masked`), canonical `< p256`, and exact `(-a) mod p256`. -/
def p256OppRel (as rs : List (BitVec 64)) : Prop :=
  bvVals rs = P256AddSubMath.p256_opp (bvVals as) ∧
  limbsVal rs = (P256AddSubMath.p256 - limbsVal as) % P256AddSubMath.p256 ∧
  limbsVal rs < P256AddSubMath.p256

/-- Postcondition relation for `p256_selectznz`: exact `if cond = 0 then as else bs` and
limb-for-limb equality with `P256AddSubMath.select4`. -/
def p256SelectznzRel (cond : BitVec 64) (as bs rs : List (BitVec 64)) : Prop :=
  rs = (if cond = 0#64 then as else bs) ∧
  bvVals rs = P256AddSubMath.select4 cond.toNat (bvVals as) (bvVals bs)

/-- Four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p256_add`. -/
def p256AddSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 4
    (fun as bs => limbsVal as < P256AddSubMath.p256 ∧ limbsVal bs < P256AddSubMath.p256)
    p256AddRel

/-- Four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p256_sub`. -/
def p256SubSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 4
    (fun as bs => limbsVal as < P256AddSubMath.p256 ∧ limbsVal bs < P256AddSubMath.p256)
    p256SubRel

/-- Two-layout `Spec.or` specification (`disjoint ∨ out=a`) for `p256_opp`. -/
def p256OppSpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 4 (fun as => limbsVal as < P256AddSubMath.p256) p256OppRel

/-- Disjoint layout `(out, cond, pa, pb)` for `p256_selectznz`. -/
def p256SelectDisjointSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, cond, pa, pb, ()) m Q _ =>
    ∃ (as bs out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ bs.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = 4 → p256SelectznzRel cond as bs rs →
        (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs ⋆ R) m' → Q () m'

/-- In-place `out = pa` layout for `p256_selectznz`. -/
def p256SelectAliasASpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, cond, pa, pb, ()) m Q _ =>
    out = pa ∧
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ bs.length = 4 ∧
      (array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = 4 → p256SelectznzRel cond as bs rs →
        (array64 pa rs ⋆ array64 pb bs ⋆ R) m' → Q () m'

/-- In-place `out = pb` layout for `p256_selectznz`. -/
def p256SelectAliasBSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, cond, pa, pb, ()) m Q _ =>
    out = pb ∧
    ∃ (as bs : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ bs.length = 4 ∧
      (array64 pa as ⋆ array64 pb bs ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = 4 → p256SelectznzRel cond as bs rs →
        (array64 pa as ⋆ array64 pb rs ⋆ R) m' → Q () m'

/-- Fully aliased `out = pa = pb` layout for `p256_selectznz`. -/
def p256SelectAliasABSpec : Spec [i64, i64, i64, i64] [] :=
  fun (out, cond, pa, pb, ()) m Q _ =>
    out = pa ∧ pb = pa ∧
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧
      (array64 pa as ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m', rs.length = 4 → p256SelectznzRel cond as as rs →
        (array64 pa rs ⋆ R) m' → Q () m'

/-- Combined four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for
`p256_selectznz(out, cond, pa, pb)`. -/
def p256SelectznzSpec : Spec [i64, i64, i64, i64] [] :=
  Spec.or p256SelectDisjointSpec
    (Spec.or p256SelectAliasASpec
      (Spec.or p256SelectAliasBSpec p256SelectAliasABSpec))

/-- Contract environment for `p256AddSubModule`. -/
def p256AddSubEnv : Env := fun f as rs =>
  if f = "p256_add" then
    if h : as = [i64, i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ p256AddSpec else fun _ _ _ _ => False
  else if f = "p256_sub" then
    if h : as = [i64, i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ p256SubSpec else fun _ _ _ _ => False
  else if f = "p256_opp" then
    if h : as = [i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ p256OppSpec else fun _ _ _ _ => False
  else if f = "p256_selectznz" then
    if h : as = [i64, i64, i64, i64] ∧ rs = [] then h.1 ▸ h.2 ▸ p256SelectznzSpec
    else fun _ _ _ _ => False
  else fun _ _ _ _ => False

/-- Public 4-load leakage trace for `load4K p`. -/
abbrev p256ASLoad4Leak := Kit.load4Leak

/-- Public 4-store leakage trace for `store4K p`. -/
abbrev p256ASStore4Leak := Kit.store4Leak

/-- Public leakage trace for `p256_add`, `p256_sub`, `p256_selectznz` (`8` loads, `4` stores). -/
def p256ASBinLeak (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  p256ASLoad4Leak pub.2.1 ++ p256ASLoad4Leak pub.2.2 ++ p256ASStore4Leak pub.1

/-- Public leakage trace for `p256_opp` (`4` loads, `4` stores). -/
def p256ASUnaryLeak (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  p256ASLoad4Leak pub.2 ++ p256ASStore4Leak pub.1

/-- Secret state for `p256_add` and `p256_sub` constant-time contracts. -/
structure P256ASBinSec where
  as : List (BitVec 64)
  bs : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Secret state for `p256_opp` constant-time contract. -/
structure P256ASUnarySec where
  as : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Secret state for `p256_selectznz` constant-time contract: BOTH `cond` and limb buffers are
secret; only the three pointers `(out, pa, pb)` are public! -/
structure P256SelectznzSec where
  cond : BitVec 64
  as : List (BitVec 64)
  bs : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Unconstrained 4-limb (32-byte) field slot at `p` for multi-layout `ObsSem.ct` contracts. -/
abbrev p256ASFe4Any := Kit.kitFe4Any

/-- Constant-time heap-footprint preservation + deterministic public leakage trace contract. -/
abbrev p256ASCtPres := Kit.kitCtPres

/-- Five-layout `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨ pa=pb`)
for `p256_add` and `p256_sub`. -/
def p256ASBinCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  Kit.kitBin5CtSpec p256ASBinLeak

/-- Two-layout `ObsSem.ct` specification (`disjoint ∨ out=pa`) for `p256_opp`. -/
def p256ASUnCtSpec : SpecG LeakTrace [i64, i64] [] :=
  Kit.kitUn2CtSpec p256ASUnaryLeak

/-- Five-layout `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨ pa=pb`)
for `p256_selectznz` with secret `cond`. -/
def p256ASSelCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, _, pa, pb, ()) m tr Q X =>
    Kit.kitBin5CtSpec p256ASBinLeak (out, pa, pb, ()) m tr Q X

end

/-! ## 1. Pure Valuation Bridges (`P256AddSubMath ↔ WS / SatKSpec`) -/

private theorem evalSat_eq_wsEval : ∀ xs : List Nat,
    P256AddSubMath.evalSat xs = WS.eval WS.bound64 xs
  | [] => rfl
  | x :: xs => by
    change x + 2 ^ 64 * P256AddSubMath.evalSat xs = x + 2 ^ 64 * WS.eval WS.bound64 xs
    rw [evalSat_eq_wsEval xs]

private theorem evalSat_bvVals (xs : List (BitVec 64)) :
    P256AddSubMath.evalSat (bvVals xs) = limbsVal xs := by
  rw [evalSat_eq_wsEval, eval_bvVals]

private theorem evalSat_argVals (xs : List (Arg Val i64)) :
    P256AddSubMath.evalSat (argVals xs) = limbsArg xs := by
  rw [evalSat_eq_wsEval, eval_argVals]

private theorem p256Limbs64_bvVals {n : Nat} {xs : List (BitVec 64)} (h : xs.length = n) :
    P256AddSubMath.Limbs64 n (bvVals xs) := by
  have hw := limbs64_bvVals h
  exact ⟨hw.1, hw.2⟩

private theorem p256Limbs_eq_argVals :
    argVals [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2,
      .imm P256ADX.p256_3] = P256AddSubMath.p256Limbs := by
  decide

private theorem p256Limbs5_eval :
    limbsArg [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2,
      .imm P256ADX.p256_3, .imm 0#64] = P256AddSubMath.p256 := by
  decide

private theorem p256_wsSubBorrow_step (bin : Bool) (a b : Nat) (as bs : List Nat) :
    ∃ bo : Bool,
      bo.toNat = (P256AddSubMath.subBorrow64 bin.toNat a b).2 ∧
      WS.subBorrow WS.bound64 bin (a :: as) (b :: bs) =
        ((P256AddSubMath.subBorrow64 bin.toNat a b).1 :: (WS.subBorrow WS.bound64 bo as bs).1,
         (WS.subBorrow WS.bound64 bo as bs).2) := by
  refine ⟨decide (a < b + bin.toNat), ?_, ?_⟩
  · dsimp only [P256AddSubMath.subBorrow64]
    by_cases h : b + bin.toNat ≤ a <;>
      simp [h, show (a < b + bin.toNat) ↔ ¬ (b + bin.toNat ≤ a) by omega]
  · dsimp only [WS.subBorrow, List.headD, List.tail, P256AddSubMath.subBorrow64]
    rw [WS.tl_bound64]
    have hB : WS.bound64 0 = 2 ^ 64 := rfl
    rw [hB]
    by_cases h : b + bin.toNat ≤ a <;>
      simp [h, show (a < b + bin.toNat) ↔ ¬ (b + bin.toNat ≤ a) by omega]

private theorem p256_wsSubBorrow4_eq_sub4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    let (ds, bw) := WS.subBorrow WS.bound64 false [a0, a1, a2, a3] [b0, b1, b2, b3]
    (ds, bw.toNat) = P256AddSubMath.sub4 [a0, a1, a2, a3] [b0, b1, b2, b3] := by
  obtain ⟨bo0, hw0, h0⟩ := p256_wsSubBorrow_step false a0 b0 [a1, a2, a3] [b1, b2, b3]
  obtain ⟨bo1, hw1, h1⟩ := p256_wsSubBorrow_step bo0 a1 b1 [a2, a3] [b2, b3]
  obtain ⟨bo2, hw2, h2⟩ := p256_wsSubBorrow_step bo1 a2 b2 [a3] [b3]
  obtain ⟨bo3, hw3, h3⟩ := p256_wsSubBorrow_step bo2 a3 b3 [] []
  rw [h0, h1, h2, h3]
  dsimp only [WS.subBorrow, P256AddSubMath.sub4, P256AddSubMath.limb, List.getD, Option.getD]
    at hw0 hw1 hw2 hw3 ⊢
  simp only [Bool.toNat_false, List.getElem?_cons_zero, List.getElem?_cons_succ]
    at hw0 hw1 hw2 hw3 ⊢
  rw [hw0] at hw1 ⊢; rw [hw1] at hw2 ⊢; rw [hw2] at hw3 ⊢; rw [hw3]

/-! ## 2. Register-Level WP Proofs Refining `P256AddSubMath` Limb-for-Limb -/

/-- Exact refinement of `P256AddSubMath.p256_add` by `p256AddCoreK`. -/
public theorem p256AddCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (haLt : limbsArg [a0, a1, a2, a3] < P256AddSubMath.p256)
    (hbLt : limbsArg [b0, b1, b2, b3] < P256AddSubMath.p256)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      bvVals [z0, z1, z2, z3] =
        P256AddSubMath.p256_add (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) →
      limbsVal [z0, z1, z2, z3] =
        (limbsArg [a0, a1, a2, a3] + limbsArg [b0, b1, b2, b3]) % P256AddSubMath.p256 →
      limbsVal [z0, z1, z2, z3] < P256AddSubMath.p256 →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256AddCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold p256AddCoreK
  refine addK_spec [a0, a1, a2, a3] [b0, b1, b2, b3] _ fun s4 c hsLen hsAdd => ?_
  obtain ⟨s0, s1, s2, s3, rfl⟩ := list4_arg_eq hsLen
  dsimp only [wp, Op.wp, OpCode.wp, vals]
  let c64 : BitVec 64 := BitVec.ofNat 64 c.val.toNat
  have hc64_nat : c64.toNat = c.val.toNat := by dsimp only [c64]; cases c.val <;> decide
  have hsum5 : limbsArg ([s0, s1, s2, s3] ++ [.var c64]) =
      limbsArg [a0, a1, a2, a3] + limbsArg [b0, b1, b2, b3] := by
    have hadd := WS.add'_correct WS.bound64_pos (argVals [a0, a1, a2, a3])
      (argVals [b0, b1, b2, b3]) 0 (Nat.le_refl _)
    rw [hsAdd] at hadd
    obtain ⟨hlo, hhi⟩ := Prod.mk.inj hadd
    rw [← eval_argVals, argVals_append, WS.eval_app, argVals_length]
    change WS.eval WS.bound64 (argVals [s0, s1, s2, s3]) +
      WS.weight WS.bound64 4 * WS.eval WS.bound64 [c64.toNat] = _
    rw [hlo, WS.eval_encode WS.bound64_pos, hc64_nat, hhi]
    simp only [WS.eval, Nat.mul_zero, Nat.add_zero, Nat.zero_add,
      show (argVals [a0, a1, a2, a3]).length = 4 from rfl]
    rw [Nat.mod_add_div, eval_argVals, eval_argVals]
  have hltP : limbsArg [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2,
      .imm P256ADX.p256_3, .imm 0#64] < 2 ^ (64 * 4) := by
    rw [p256Limbs5_eval]; exact P256AddSubMath.p256_lt_pow256
  have hltSub : limbsArg ([s0, s1, s2, s3] ++ [.var c64]) <
      limbsArg [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2,
        .imm P256ADX.p256_3, .imm 0#64] + 2 ^ (64 * 4) := by
    rw [hsum5, p256Limbs5_eval]
    have hp_lt := P256AddSubMath.p256_lt_pow256
    omega
  refine condSubK_val_spec 4 ([s0, s1, s2, s3] ++ [.var c64])
    [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2,
     .imm P256ADX.p256_3, .imm 0#64] (by exact Nat.le_succ 4) (by exact Nat.le_refl 5)
    hltP hltSub _ fun out4 hoLen hoVal => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hoLen
  rw [hsum5, p256Limbs5_eval] at hoVal
  have hmod : limbsVal [z0, z1, z2, z3] =
      (limbsArg [a0, a1, a2, a3] + limbsArg [b0, b1, b2, b3]) % P256AddSubMath.p256 := by
    rw [hoVal]
    generalize limbsArg [a0, a1, a2, a3] = A at haLt ⊢
    generalize limbsArg [b0, b1, b2, b3] = Bv at hbLt ⊢
    generalize P256AddSubMath.p256 = P at haLt hbLt ⊢
    by_cases hlt : A + Bv < P
    · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    · simp only [hlt, ↓reduceIte]
      have hdecomp : A + Bv = (A + Bv - P) + P * 1 := by omega
      conv => rhs; rw [hdecomp]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hltOut : limbsVal [z0, z1, z2, z3] < P256AddSubMath.p256 := by
    rw [hmod]; exact Nat.mod_lt _ P256AddSubMath.p256_pos
  have haL : P256AddSubMath.Limbs64 4 (argVals [a0, a1, a2, a3]) := by
    have hw := limbs64_argVals (xs := [a0, a1, a2, a3]) rfl; exact ⟨hw.1, hw.2⟩
  have hbL : P256AddSubMath.Limbs64 4 (argVals [b0, b1, b2, b3]) := by
    have hw := limbs64_argVals (xs := [b0, b1, b2, b3]) rfl; exact ⟨hw.1, hw.2⟩
  have ⟨hmL, hmVal, _⟩ := P256AddSubMath.p256_add_correct haL hbL
    (by rw [evalSat_argVals]; exact haLt) (by rw [evalSat_argVals]; exact hbLt)
  rw [evalSat_argVals, evalSat_argVals] at hmVal
  have hbv : bvVals [z0, z1, z2, z3] =
      P256AddSubMath.p256_add (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) := by
    apply P256AddSubMath.eq_of_limbs64_evalSat_eq
      (p256Limbs64_bvVals (xs := [z0, z1, z2, z3]) rfl) hmL
    rw [evalSat_bvVals, hmod, hmVal]
  exact hk z0 z1 z2 z3 hbv hmod hltOut

/-- Exact refinement of `P256AddSubMath.p256_sub` by `p256SubCoreK`. -/
public theorem p256SubCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      bvVals [z0, z1, z2, z3] =
        P256AddSubMath.p256_sub (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256SubCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold p256SubCoreK
  refine subBorrowK_spec [a0, a1, a2, a3] [b0, b1, b2, b3] (.imm false) _
    fun d4 bw hdLen hdSub => ?_
  obtain ⟨d0, d1, d2, d3, rfl⟩ := list4_arg_eq hdLen
  have hsub4 : P256AddSubMath.sub4 (argVals [a0, a1, a2, a3]) (argVals [b0, b1, b2, b3]) =
      (argVals [d0, d1, d2, d3], bw.val.toNat) := by
    have heq := p256_wsSubBorrow4_eq_sub4 a0.val.toNat a1.val.toNat a2.val.toNat a3.val.toNat
      b0.val.toNat b1.val.toNat b2.val.toNat b3.val.toNat
    have hf : (Arg.imm false : Arg Val .bool).val = false := rfl
    rw [hf] at hdSub
    dsimp only [argVals, List.map] at hdSub ⊢
    rw [hdSub] at heq
    exact heq.symm
  refine addK_spec [d0, d1, d2, d3]
    [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2, .imm P256ADX.p256_3] _
    fun s4 c hsLen hsAdd => ?_
  obtain ⟨s0, s1, s2, s3, rfl⟩ := list4_arg_eq hsLen
  have hadd4 : P256AddSubMath.add4 (argVals [d0, d1, d2, d3]) P256AddSubMath.p256Limbs =
      (argVals [s0, s1, s2, s3], c.val.toNat) := by
    rw [← p256Limbs_eq_argVals]
    rw [← hsAdd]; rfl
  refine selectNK_spec bw [s0, s1, s2, s3] [d0, d1, d2, d3] _ rfl fun out4 hoLen hsel _ => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hoLen
  refine hk z0 z1 z2 z3 ?_
  unfold P256AddSubMath.p256_sub
  rw [hsub4]
  dsimp only
  rw [hadd4]
  dsimp only
  rw [hsel]
  cases bw.val <;> rfl

/-- Exact refinement of `P256AddSubMath.p256_opp` by `p256OppCoreK`. -/
public theorem p256OppCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      bvVals [z0, z1, z2, z3] = P256AddSubMath.p256_opp (argVals [a0, a1, a2, a3]) →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256OppCoreK a0 a1 a2 a3 k) m := by
  unfold p256OppCoreK
  refine p256SubCoreK_spec (.imm 0#64) (.imm 0#64) (.imm 0#64) (.imm 0#64) a0 a1 a2 a3 _
    fun z0 z1 z2 z3 hsub => ?_
  exact hk z0 z1 z2 z3 hsub

/-- Exact refinement of `P256AddSubMath.select4` by `p256SelectznzCoreK`. -/
public theorem p256SelectznzCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64}
    (cond a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      p256SelectznzRel cond.val [a0.val, a1.val, a2.val, a3.val]
        [b0.val, b1.val, b2.val, b3.val] [z0, z1, z2, z3] →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256SelectznzCoreK cond a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold p256SelectznzCoreK
  dsimp only [OpCode.ne]
  rw [wp_let_cmp_eq]
  dsimp only [vals, Arg.val, i64, liftCmp, Ty.hasFloat, Ty.isFloatTree]
  rw [ite_eq_right (by decide), evalBits_ne_bne]
  dsimp only [cast_eq]
  refine selectNK_spec (.var (cond.val != 0#64)) [b0, b1, b2, b3] [a0, a1, a2, a3] _ rfl
    fun out4 hoLen hsel hval => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hoLen
  refine hk z0 z1 z2 z3 ⟨?_, ?_⟩
  · rw [hval]
    by_cases h0 : cond.val = 0#64
    · simp [h0]
    · simp [h0]
  · rw [hsel]
    dsimp only [WS.select', P256AddSubMath.select4, P256AddSubMath.select64,
      P256AddSubMath.limb, argVals, bvVals, List.map, List.getD, Option.getD]
    by_cases h0 : cond.val = 0#64
    · rw [h0]; rfl
    · have hne : cond.val.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      have hbne : (cond.val != 0#64) = true := bne_iff_ne.mpr h0
      rw [hbne]
      simp only [hne, ↓reduceIte, List.getElem?_cons_zero, List.getElem?_cons_succ]
      rfl

/-! ## 3. Four-Layout Aliasing Correctness & `ModuleOk` -/

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p256_add`. -/
public theorem p256_add_correct (Γ : Env) :
    ∀ args m Q X, p256AddSpec args m Q X → Func.spec Γ p256Add args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨haLt, hbLt⟩ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, p256Add]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
    subst hB
    refine p256AddCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var b0) (.var b1) (.var b2) (.var b3) haLt hbLt _ fun z0 z1 z2 z3 hbv hmod hlt => ?_
    refine store4K_spec hout0 hm fun m' hm' => ?_
    exact hQ [z0, z1, z2, z3] m' rfl ⟨hbv, hmod, hlt⟩ hm'

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p256_sub`. -/
public theorem p256_sub_correct (Γ : Env) :
    ∀ args m Q X, p256SubSpec args m Q X → Func.spec Γ p256Sub args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 ⟨haLt, hbLt⟩ hloadA hloadB hm hQ => by
    dsimp only [Func.wp, p256Sub]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
    subst hB
    refine p256SubCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var b0) (.var b1) (.var b2) (.var b3) _ fun z0 z1 z2 z3 hbv => ?_
    refine store4K_spec hout0 hm fun m' hm' => ?_
    have ⟨_, _, hint, hlt⟩ := P256AddSubMath.p256_sub_correct
      (p256Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)
      (p256Limbs64_bvVals (xs := [b0, b1, b2, b3]) rfl)
      (by rw [evalSat_bvVals]; exact haLt)
      (by rw [evalSat_bvVals]; exact hbLt)
    change bvVals [z0, z1, z2, z3] =
      P256AddSubMath.p256_sub (bvVals [a0, a1, a2, a3]) (bvVals [b0, b1, b2, b3]) at hbv
    simp only [← hbv, evalSat_bvVals] at hint hlt
    exact hQ [z0, z1, z2, z3] m' rfl ⟨hbv, hint, hlt⟩ hm'

/-- Two-layout aliasing correctness (`disjoint ∨ out=a`) for `p256_opp`. -/
public theorem p256_opp_correct (Γ : Env) :
    ∀ args m Q X, p256OppSpec args m Q X → Func.spec Γ p256Opp args m Q X :=
  unaryAllLayouts_prove fun out pa as out0 Rout m Q X has hout0 haLt hloadA hm hQ => by
    dsimp only [Func.wp, p256Opp]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine p256OppCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3) _ fun z0 z1 z2 z3 hbv => ?_
    refine store4K_spec hout0 hm fun m' hm' => ?_
    have ⟨_, hmod, _, hlt⟩ := P256AddSubMath.p256_opp_correct
      (p256Limbs64_bvVals (xs := [a0, a1, a2, a3]) rfl)
      (by rw [evalSat_bvVals]; exact haLt)
    change bvVals [z0, z1, z2, z3] = P256AddSubMath.p256_opp (bvVals [a0, a1, a2, a3]) at hbv
    simp only [← hbv, evalSat_bvVals] at hmod hlt
    exact hQ [z0, z1, z2, z3] m' rfl ⟨hbv, hmod, hlt⟩ hm'

private theorem p256_selectznz_core_wp (Γ : Env) (out cond pa pb : BitVec 64)
    (as bs out0 : List (BitVec 64)) (Rout : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hbs : bs.length = 4) (hout0 : out0.length = 4)
    (hloadA : ∀ (i : Nat) (hi : i < 4),
      loadVal m i64 (pa + BitVec.ofNat 64 (8 * i)) = some (as[i]'(has ▸ hi)))
    (hloadB : ∀ (i : Nat) (hi : i < 4),
      loadVal m i64 (pb + BitVec.ofNat 64 (8 * i)) = some (bs[i]'(hbs ▸ hi)))
    (hm : (array64 out out0 ⋆ Rout) m)
    (hQ : ∀ rs m', rs.length = 4 → p256SelectznzRel cond as bs rs →
      (array64 out rs ⋆ Rout) m' → Q () m') :
    Func.wp Γ p256Selectznz (out, cond, pa, pb, ()) m Q X := by
  dsimp only [Func.wp, p256Selectznz]
  refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
  subst hA
  refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
  subst hB
  refine p256SelectznzCoreK_spec (.var cond) (.var a0) (.var a1) (.var a2) (.var a3)
    (.var b0) (.var b1) (.var b2) (.var b3) _ fun z0 z1 z2 z3 hrel => ?_
  refine store4K_spec hout0 hm fun m' hm' => ?_
  exact hQ [z0, z1, z2, z3] m' rfl hrel hm'

/-- Four-layout aliasing correctness (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for
`p256_selectznz`. -/
public theorem p256_selectznz_correct (Γ : Env) :
    ∀ args m Q X, p256SelectznzSpec args m Q X → Func.spec Γ p256Selectznz args m Q X := by
  refine Spec.impl_or ?_ (Spec.impl_or ?_ (Spec.impl_or ?_ ?_))
  · rintro ⟨out, cond, pa, pb, ⟨⟩⟩ m Q X ⟨as, bs, out0, R, has, hbs, hout0, hm, hQ⟩
    exact p256_selectznz_core_wp Γ out cond pa pb as bs out0 (array64 pa as ⋆ array64 pb bs ⋆ R)
      m Q X has hbs hout0
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ array64 pb bs ⋆ R)
        (has ▸ hi) (sep_ac hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 out out0 ⋆ array64 pa as ⋆ R)
        (hbs ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hrel hm' => hQ rs m' hrs hrel (sep_ac hm'))
  · rintro ⟨out, cond, pa, pb, ⟨⟩⟩ m Q X ⟨rfl, as, bs, R, has, hbs, hm, hQ⟩
    exact p256_selectznz_core_wp Γ out cond out pb as bs as (array64 pb bs ⋆ R)
      m Q X has hbs has
      (fun i hi => loadVal_array64 (i := i) (R := array64 pb bs ⋆ R) (has ▸ hi) (sep_ac hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 out as ⋆ R) (hbs ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hrel hm' => hQ rs m' hrs hrel (sep_ac hm'))
  · rintro ⟨out, cond, pa, pb, ⟨⟩⟩ m Q X ⟨rfl, as, bs, R, has, hbs, hm, hQ⟩
    exact p256_selectznz_core_wp Γ out cond pa out as bs bs (array64 pa as ⋆ R)
      m Q X has hbs hbs
      (fun i hi => loadVal_array64 (i := i) (R := array64 out bs ⋆ R) (has ▸ hi) (sep_ac hm))
      (fun i hi => loadVal_array64 (i := i) (R := array64 pa as ⋆ R) (hbs ▸ hi) (sep_ac hm))
      (sep_ac hm) (fun rs m' hrs hrel hm' => hQ rs m' hrs hrel (sep_ac hm'))
  · rintro ⟨out, cond, pa, pb, ⟨⟩⟩ m Q X ⟨hout, hpb, as, R, has, hm, hQ⟩
    subst hout; subst hpb
    exact p256_selectznz_core_wp Γ pb cond pb pb as as as R m Q X has has has
      (fun i hi => loadVal_array64 (i := i) (R := R) (has ▸ hi) hm)
      (fun i hi => loadVal_array64 (i := i) (R := R) (has ▸ hi) hm)
      hm hQ

public theorem p256Add_wf : Func.Wf p256Add := by t_wf_reify
public theorem p256Sub_wf : Func.Wf p256Sub := by t_wf_reify
public theorem p256Opp_wf : Func.Wf p256Opp := by t_wf_reify
public theorem p256Selectznz_wf : Func.Wf p256Selectznz := by t_wf_reify
public theorem p256AddSubModule_checkAcyclic : p256AddSubModule.checkAcyclic = true := by rfl

/-- Closed `ModuleOk` proof for `p256AddSubModule` (`<= std3`). -/
public theorem p256AddSub_moduleOk : ModuleOk p256AddSubEnv p256AddSubModule :=
  Module.moduleOk_of_checkAcyclic p256AddSubModule_checkAcyclic
    (fun f hf => by
      dsimp only [p256AddSubModule] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact p256Add_wf
      · exact p256Sub_wf
      · exact p256Opp_wf
      · exact p256Selectznz_wf)
    (fun f hf => by
      dsimp only [p256AddSubModule] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact p256_add_correct p256AddSubEnv
      · exact p256_sub_correct p256AddSubEnv
      · exact p256_opp_correct p256AddSubEnv
      · exact p256_selectznz_correct p256AddSubEnv)

/-! ## 4. DOIT Constant-Time Proofs (`fnIsDoitSafe` & `Func.IsCT`) -/

public theorem p256Add_doitSafe : fnIsDoitSafe p256AddFn = true := by t_kernel_rfl
public theorem p256Sub_doitSafe : fnIsDoitSafe p256SubFn = true := by t_kernel_rfl
public theorem p256Opp_doitSafe : fnIsDoitSafe p256OppFn = true := by t_kernel_rfl
public theorem p256Selectznz_doitSafe : fnIsDoitSafe p256SelectznzFn = true := by t_kernel_rfl

private theorem p256AddCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256AddCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold p256AddCoreK
  refine addK_len_ct _ _ _ fun s4 c hs => ?_
  refine ⟨rfl, condSubK_len_ct 4 _ _ (by rw [List.length_append, hs]; exact Nat.le_succ 4) _
    fun out4 hout => ?_⟩
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hout
  exact hk z0 z1 z2 z3

private theorem p256SelectznzCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (cond a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256SelectznzCoreK cond a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold p256SelectznzCoreK
  refine ⟨rfl, selectNK_len_ct _ _ _ _ rfl fun out4 hout4 => ?_⟩
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hout4
  exact hk z0 z1 z2 z3

private theorem p256SubCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a0 a1 a2 a3 b0 b1 b2 b3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256SubCoreK a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold p256SubCoreK
  refine subBorrowK_len_ct _ _ _ _ fun d4 bw hd => ?_
  refine addK_len_ct _ _ _ fun s4 _ hs => ?_
  refine selectNK_len_ct bw s4 d4 _ (by omega) fun out4 hout => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq (by rw [hout, hs, hd]; rfl)
  exact hk z0 z1 z2 z3

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p256_add`. -/
public theorem p256Add_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P256ASBinSec)
      Γ p256Add
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p256ASBinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Add]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256AddCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun _ _ => ?_
  dsimp only [wpGen, p256ASBinLeak]; simp only [List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p256_sub`. -/
public theorem p256Sub_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P256ASBinSec)
      Γ p256Sub
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p256ASBinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Sub]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256SubCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun _ _ => ?_
  dsimp only [wpGen, p256ASBinLeak]; simp only [List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p256_opp`. -/
public theorem p256Opp_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := P256ASUnarySec)
      Γ p256Opp
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2 sec.as ⋆ sec.R) sec.m)
      p256ASUnaryLeak := by
  rintro ⟨out, pa⟩ ⟨as, out0, R, m⟩ tr₀ ⟨has, hout, hm⟩
  dsimp only at has hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, p256Opp]
  refine load4K_ct (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine p256SubCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout (R := array64 pa _ ⋆ R) (sep_ac hm) fun _ _ => ?_
  dsimp only [wpGen, p256ASUnaryLeak]; simp only [List.append_assoc]

/-- Semantic DOIT constant-time contract (`Func.IsCT`) for `p256_selectznz`: BOTH `cond` and
limb values are secret (`Sec`), proving leakage trace depends ONLY on `(out, pa, pb)`. -/
public theorem p256Selectznz_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P256SelectznzSec)
      Γ p256Selectznz
      (fun pub sec => (pub.1, sec.cond, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p256ASBinLeak := by
  rintro ⟨out, pa, pb⟩ ⟨cond, as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Selectznz]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256SelectznzCoreK_ct _ _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun _ _ => ?_
  dsimp only [wpGen, p256ASBinLeak]; simp only [List.append_assoc]

/-- Five-layout aliased DOIT `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨
pa=pb`) for `p256_add`. -/
public theorem p256Add_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256ASBinCtSpec args m tr Q X →
      p256Add.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, pb, ⟨⟩⟩ m tr Q X hspec
  refine kitBin5Layouts_ct
    (G := fun o a b => p256Add.wpGen ObsSem.ct Γ (o, a, b, ()) m tr Q X)
    (fun o a b as bs out0 _ _ _ has hbs hout hma hmb hmo hk => ?_) hspec
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Add]
  refine load4K_ct hma <| load4K_ct hmb ?_
  refine p256AddCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout hmo fun m' hm' => ?_
  have hk' := hk [z0, z1, z2, z3] m' rfl hm'
  dsimp only [wpGen, p256ASBinLeak] at hk' ⊢
  simpa only [List.append_assoc] using hk'

/-- Five-layout aliased DOIT `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨
pa=pb`) for `p256_sub`. -/
public theorem p256Sub_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256ASBinCtSpec args m tr Q X →
      p256Sub.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, pb, ⟨⟩⟩ m tr Q X hspec
  refine kitBin5Layouts_ct
    (G := fun o a b => p256Sub.wpGen ObsSem.ct Γ (o, a, b, ()) m tr Q X)
    (fun o a b as bs out0 _ _ _ has hbs hout hma hmb hmo hk => ?_) hspec
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Sub]
  refine load4K_ct hma <| load4K_ct hmb ?_
  refine p256SubCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout hmo fun m' hm' => ?_
  have hk' := hk [z0, z1, z2, z3] m' rfl hm'
  dsimp only [wpGen, p256ASBinLeak] at hk' ⊢
  simpa only [List.append_assoc] using hk'

/-- Two-layout aliased DOIT `ObsSem.ct` specification (`disjoint ∨ out=pa`) for `p256_opp`. -/
public theorem p256Opp_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256ASUnCtSpec args m tr Q X →
      p256Opp.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, ⟨⟩⟩ m tr Q X hspec
  refine kitUn2Layouts_ct
    (G := fun o a => p256Opp.wpGen ObsSem.ct Γ (o, a, ()) m tr Q X)
    (fun o a as out0 _ _ has hout hma hmo hk => ?_) hspec
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, p256Opp]
  refine load4K_ct hma ?_
  refine p256SubCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout hmo fun m' hm' => ?_
  have hk' := hk [z0, z1, z2, z3] m' rfl hm'
  dsimp only [wpGen, p256ASUnaryLeak] at hk' ⊢
  simpa only [List.append_assoc] using hk'

/-- Five-layout aliased DOIT `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨
pa=pb`) for `p256_selectznz` with secret `cond`. -/
public theorem p256Selectznz_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256ASSelCtSpec args m tr Q X →
      p256Selectznz.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, cond, pa, pb, ⟨⟩⟩ m tr Q X hspec
  refine kitBin5Layouts_ct (X := X)
    (G := fun o a b => p256Selectznz.wpGen ObsSem.ct Γ (o, cond, a, b, ()) m tr Q X)
    (fun o a b as bs out0 _ _ _ has hbs hout hma hmb hmo hk => ?_) hspec
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Selectznz]
  refine load4K_ct hma <| load4K_ct hmb ?_
  refine p256SelectznzCoreK_ct _ _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout hmo fun m' hm' => ?_
  have hk' := hk [z0, z1, z2, z3] m' rfl hm'
  dsimp only [wpGen, p256ASBinLeak] at hk' ⊢
  simpa only [List.append_assoc] using hk'

end LeanQbe.T.Examples.FiatCrypto.P256
