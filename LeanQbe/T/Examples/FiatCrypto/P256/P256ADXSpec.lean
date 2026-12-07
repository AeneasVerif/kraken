module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.WfLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Sat.SatKSpec
public import LeanQbe.T.Examples.FiatCrypto.P256.P256ADXProg
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Arith

/-!
# Functional Correctness, Aliasing, `ModuleOk`, & DOIT CT for `P256ADX`
(`FiatCrypto.P256.P256ADXSpec`)

Proves end-to-end `Func.spec` correctness for `p256Mul` (`"p256_mul"`) across all four pointer
aliasing layouts (`disjoint ∨ out = a ∨ out = b ∨ out = a = b` via `Spec.or` /
`Kit.binAllLayoutsSpec`) and `p256Sqr` (`"p256_sqr"`) across both unary layouts
(`disjoint ∨ out = a` via `Kit.unaryAllLayoutsSpec`), limb-exact refinement of pure
`P256ADX.p256Mul` / `P256ADX.p256Sqr`, `p256_moduleOk : ModuleOk p256Env p256Module`,
syntactic `fnIsDoitSafe = true`, and semantic `Func.IsCT` (`ObsSem.ct` noninterference)
in `<= std3`.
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

/-- Postcondition relation for `p256_mul(out, pa, pb)`: modular Montgomery congruence for all
4-limb `as` (`< 2^256`) whenever `limbsVal bs < p256`, plus canonical `< p256` output and
limb-for-limb equality with `P256ADX.p256Mul` whenever `limbsVal as < p256`. -/
def p256MulRel (as bs rs : List (BitVec 64)) : Prop :=
  (P256ADX.p256R * limbsVal rs) % P256ADX.p256 =
    (limbsVal as * limbsVal bs) % P256ADX.p256 ∧
  (limbsVal as < P256ADX.p256 →
    limbsVal rs < P256ADX.p256 ∧
    limbsVal rs = P256ADX.p256MontMul (limbsVal as) (limbsVal bs) ∧
    bvVals rs = P256ADX.p256Mul (bvVals as) (bvVals bs))

/-- Postcondition relation for `p256_sqr(out, pa)`: canonical `< p256` Montgomery output and
limb-for-limb equality with `P256ADX.p256Sqr` for all `limbsVal as < 2^256 - 2^223`. -/
def p256SqrRel (as rs : List (BitVec 64)) : Prop :=
  (P256ADX.p256R * limbsVal rs) % P256ADX.p256 =
    (limbsVal as * limbsVal as) % P256ADX.p256 ∧
  limbsVal rs < P256ADX.p256 ∧
  limbsVal rs = P256ADX.p256MontSqr (limbsVal as) ∧
  bvVals rs = P256ADX.p256Sqr (bvVals as)

/-- Four-layout `Spec.or` specification (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`) for `p256_mul`. -/
def p256MulSpec : Spec [i64, i64, i64] [] :=
  binAllLayoutsSpec 4 (fun _ bs => limbsVal bs < P256ADX.p256) p256MulRel

/-- Two-layout `Spec.or` specification (`disjoint ∨ out=a`) for `p256_sqr`. -/
def p256SqrSpec : Spec [i64, i64] [] :=
  unaryAllLayoutsSpec 4 (fun as => limbsVal as < 2 ^ 256 - 2 ^ 223) p256SqrRel

/-- Contract environment for `p256Module`. -/
def p256Env : Env
  | "p256_mul", [.bits 64, .bits 64, .bits 64], [] => p256MulSpec
  | "p256_sqr", [.bits 64, .bits 64],           [] => p256SqrSpec
  | _, _, _ => fun _ _ _ _ => False

/-- Public 4-load leakage trace for `load4K p`. -/
def load4Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8#64), .load i64 (p + 16#64), .load i64 (p + 24#64)]

/-- Public 4-store leakage trace for `store4K p`. -/
def store4Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8#64), .store i64 (p + 16#64), .store i64 (p + 24#64)]

/-- Public leakage trace of `p256_mul(out, pa, pb)`: 8 loads + 4 stores, `0` branches. -/
def p256MulLeak (pub : BitVec 64 × BitVec 64 × BitVec 64) : LeakTrace :=
  load4Leak pub.2.1 ++ load4Leak pub.2.2 ++ store4Leak pub.1

/-- Public leakage trace of `p256_sqr(out, pa)`: 4 loads + 4 stores, `0` branches. -/
def p256SqrLeak (pub : BitVec 64 × BitVec 64) : LeakTrace :=
  load4Leak pub.2 ++ store4Leak pub.1

/-- Secret witness state for `p256_mul` constant-time contract. -/
structure P256MulSec where
  as : List (BitVec 64)
  bs : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Secret witness state for `p256_sqr` constant-time contract. -/
structure P256SqrSec where
  as : List (BitVec 64)
  out0 : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- Unconstrained 4-limb (32-byte) field slot at `p` for multi-layout `ObsSem.ct` contracts. -/
def p256Fe4Any (p : BitVec 64) : Mem 64 → Prop :=
  fun m => ∃ xs : List (BitVec 64), xs.length = 4 ∧ array64 p xs m

/-- Constant-time heap-footprint preservation + deterministic public leakage trace contract. -/
def p256CtPres (P : Mem 64 → Prop) (l : LeakTrace) (m : Mem 64) (tr : LeakTrace)
    (Q : PostG LeakTrace []) : Prop :=
  ∃ R : Mem 64 → Prop, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)

/-- Five-layout `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨ pa=pb`)
for 4-limb binary P-256 field kernels (`p256_mul`). -/
def p256BinCtSpec : SpecG LeakTrace [i64, i64, i64] [] := fun (out, pa, pb, ()) m tr Q _ =>
  let l := p256MulLeak (out, pa, pb)
  p256CtPres (p256Fe4Any out ⋆ p256Fe4Any pa ⋆ p256Fe4Any pb) l m tr Q ∨
  (out = pa ∧ p256CtPres (p256Fe4Any pa ⋆ p256Fe4Any pb) l m tr Q) ∨
  (out = pb ∧ p256CtPres (p256Fe4Any pa ⋆ p256Fe4Any pb) l m tr Q) ∨
  (out = pa ∧ pb = pa ∧ p256CtPres (p256Fe4Any pa) l m tr Q) ∨
  (pa = pb ∧ p256CtPres (p256Fe4Any out ⋆ p256Fe4Any pa) l m tr Q)

/-- Two-layout `ObsSem.ct` specification (`disjoint ∨ out=pa`) for 4-limb unary P-256 kernels
(`p256_sqr`). -/
def p256UnCtSpec : SpecG LeakTrace [i64, i64] [] := fun (out, pa, ()) m tr Q _ =>
  let l := p256SqrLeak (out, pa)
  p256CtPres (p256Fe4Any out ⋆ p256Fe4Any pa) l m tr Q ∨
  (out = pa ∧ p256CtPres (p256Fe4Any pa) l m tr Q)

end

public section

/-! ## 1. Helper Lemmas & `SatKSpec` Stage Specs -/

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

private theorem limbsArg_lt_pow (xs : List (Arg Val i64)) :
    limbsArg xs < 2 ^ (64 * xs.length) := by
  rw [limbsArg_eq_limbsVal]
  simpa [List.length_map] using limbsVal_lt_pow (xs.map Arg.val)

private theorem limbsArg2_lt (a0 a1 : Arg Val i64) : limbsArg [a0, a1] < 2 ^ 128 :=
  (congrArg (2 ^ ·) (rfl : 64 * ([a0, a1] : List (Arg Val i64)).length = 128)) ▸
    limbsArg_lt_pow [a0, a1]

private theorem limbsArg4_lt (a0 a1 a2 a3 : Arg Val i64) :
    limbsArg [a0, a1, a2, a3] < 2 ^ 256 :=
  (congrArg (2 ^ ·) (rfl : 64 * ([a0, a1, a2, a3] : List (Arg Val i64)).length = 256)) ▸
    limbsArg_lt_pow [a0, a1, a2, a3]

private theorem pow2_256_mul_64 : (2 : Nat) ^ 256 * 2 ^ 64 = 2 ^ (64 * 5) := by
  rw [← Nat.pow_add]

private theorem pow2_256_mul_256 : (2 : Nat) ^ 256 * 2 ^ 256 = 2 ^ (128 * 4) := by
  rw [← Nat.pow_add]

private theorem limbsArg_p256_5 :
    limbsArg [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2, .imm P256ADX.p256_3,
      .imm 0#64] = P256ADX.p256 := by decide

/-- Helper converting `WS.productScan WS.bound64` equality into positional `limbsArg` equation. -/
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

/-- Helper bounding `(WS.productScan WS.bound64 ...).2 < 2^64` whenever total `< 2^(64*(n+1))`. -/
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

/-- Helper converting `WS.productScan' WS.bound64` equality into positional `limbsArg` equation. -/
private theorem productScanRaw_to_limbsArg
    (acc : List (Arg Val i64)) (pps : List (Arg Val i64 × Arg Val i64))
    (h : Arg Val i64) (c o : Arg Val .bool)
    (zs : List (Arg Val i64)) (h' : Arg Val i64) (c' o' : Arg Val .bool)
    (hraw : WS.productScan' WS.bound64 (argVals acc) (pairVals pps)
      h.val.toNat c.val.toNat o.val.toNat =
      (argVals zs, (h'.val.toNat, c'.val.toNat, o'.val.toNat)))
    (hlt : limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
      WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) < 2 ^ (64 * pps.length)) :
    limbsArg zs =
      limbsArg (acc.take pps.length) + h.val.toNat + c.val.toNat + o.val.toNat +
        WS.eval WS.bound64 ((pairVals pps).map fun p => p.1 * p.2) := by
  obtain ⟨h1, c1, o1, hps, _⟩ := WS.product_scan'_correct WS.bound64_pos (argVals acc)
    (pairVals pps) h.val.toNat c.val.toNat o.val.toNat
  rw [hraw] at hps
  have hzs_eq : argVals zs = _ := (Prod.mk.inj hps).1
  rw [← eval_argVals, hzs_eq, WS.eval_encode WS.bound64_pos, pairVals_length, ← argVals_take,
    eval_argVals, WS.weight_bound64, Nat.mod_eq_of_lt hlt]

theorem twoStepsP256SetupK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x y : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ (xp h0c : Arg Val i64) (xt h0 : BitVec 64) (c0 : Bool),
      h0.toNat * 2 ^ 64 + xt.toNat = 2 ^ 32 * x.val.toNat →
      c0.toNat * 2 ^ 64 + xp.val.toNat = y.val.toNat + xt.toNat →
      h0c.val.toNat = h0.toNat + c0.toNat →
      wp Γ Q X (k xp h0c) m) :
    wp Γ Q X (twoStepsP256SetupK x y k) m := by
  dsimp only [twoStepsP256SetupK, i64]
  t_wp_unfold
  refine wp_addc_mk y (.var (x.val <<< (32 : Nat))) (.imm false) _ fun xp c0 hc0 => ?_
  refine wp_addc_mk (.var (x.val >>> (32 : Nat))) (.imm 0#64) (.var c0) _ fun h0c c0' hc0' => ?_
  have hsplit := shl32_lshr32_split x.val
  have h0_lt : (x.val >>> (32 : Nat)).toNat < 2 ^ 32 := by
    have hx : x.val.toNat < 2 ^ 64 := x.val.isLt
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hc0_le : c0.toNat ≤ 1 := by cases c0 <;> decide
  have hzero : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
  have hfalse : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  have hxt_val : (Arg.var (x.val <<< (32 : Nat)) : Arg Val i64).val.toNat =
      (x.val <<< (32 : Nat)).toNat := rfl
  have hh0_val : (Arg.var (x.val >>> (32 : Nat)) : Arg Val i64).val.toNat =
      (x.val >>> (32 : Nat)).toNat := rfl
  have hc0_val : (Arg.var c0 : Arg Val .bool).val.toNat = c0.toNat := rfl
  rw [hfalse, Nat.add_zero, hxt_val] at hc0
  rw [hzero, Nat.add_zero, hh0_val, hc0_val] at hc0'
  have hh0c_eq : h0c.toNat = (x.val >>> (32 : Nat)).toNat + c0.toNat :=
    drop_high_carry hc0' (by omega)
  exact hk (.var xp) (.var h0c) (x.val <<< (32 : Nat)) (x.val >>> (32 : Nat)) c0
    hsplit hc0 hh0c_eq

theorem twoStepsP256Red6K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x y a2 a3 a4 a5 : Arg Val i64)
    (hbound : limbsArg [x, y, a2, a3, a4, a5] ≤
      (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1))
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ u5, u5.length = 5 →
      (∃ q, 2 ^ 128 * limbsArg u5 = limbsArg [x, y, a2, a3, a4, a5] + q * P256ADX.p256) →
      limbsArg u5 < 2 ^ 256 + P256ADX.p256 →
      (limbsArg [x, y, a2, a3, a4, a5] ≤ (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) →
        limbsArg u5 < P256ADX.p256 + P256ADX.p256) →
      wp Γ Q X (k u5) m) :
    wp Γ Q X (twoStepsP256Red6K x y a2 a3 a4 a5 k) m := by
  unfold twoStepsP256Red6K
  refine twoStepsP256SetupK_spec x y _ fun xp h0c xt h0 c0 hmul hadd hh0c => ?_
  let pps : List (Arg Val i64 × Arg Val i64) :=
    [(.imm pow32BV, xp), (x, .imm P256ADX.p256_3), (xp, .imm P256ADX.p256_3),
     (.imm 0#64, .imm 0#64)]
  refine productScanK_spec [a2, a3, a4, a5] pps h0c (.imm false) (.imm false) _
    fun zs top c1 c2 hlen hlo _ htop_if => ?_
  have hxs_split : limbsArg [x, y, a2, a3, a4, a5] =
      x.val.toNat + 2 ^ 64 * y.val.toNat + 2 ^ 128 * limbsArg [a2, a3, a4, a5] := by
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hpps_ev : WS.eval WS.bound64 ((pairVals pps).map fun p : Nat × Nat => p.1 * p.2) =
      2 ^ 32 * xp.val.toNat + 2 ^ 64 * (P256ADX.p3 * x.val.toNat) +
        2 ^ 128 * (P256ADX.p3 * xp.val.toNat) := by
    have hpow32 : (Arg.imm pow32BV : Arg Val i64).val.toNat = 2 ^ 32 := by decide
    have hp3 : (Arg.imm P256ADX.p256_3 : Arg Val i64).val.toNat = P256ADX.p3 := by decide
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    dsimp only [pps]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil, hpow32, hp3, h0]
    change 2 ^ 32 * xp.val.toNat + 2 ^ 64 * (x.val.toNat * P256ADX.p3 +
      2 ^ 64 * (xp.val.toNat * P256ADX.p3 + 2 ^ 64 * (0 * 0 + 2 ^ 64 * 0))) = _
    grind
  let z := limbsArg ([a2, a3, a4, a5].take pps.length) + h0c.val.toNat +
    (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
    WS.eval WS.bound64 ((pairVals pps).map fun p : Nat × Nat => p.1 * p.2)
  have hz_eq : z = limbsArg [a2, a3, a4, a5] + (h0.toNat + c0.toNat) +
      2 ^ 32 * xp.val.toNat + 2 ^ 64 * (P256ADX.p3 * x.val.toNat) +
      2 ^ 128 * (P256ADX.p3 * xp.val.toNat) := by
    have htake : ([a2, a3, a4, a5] : List (Arg Val i64)).take pps.length = [a2, a3, a4, a5] := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    dsimp only [z]
    rw [htake, hh0c, hf, hpps_ev]; omega
  have hid := P256ADX.two_steps_p256_identity hxs_split hmul hadd hz_eq
  have hbnds := P256ADX.two_steps_p256_bounds x.val.isLt xp.val.isLt hid
  have hz_lt_wide : z < 2 ^ 256 + P256ADX.p256 := hbnds.2.1 hbound
  have hz_lt_320 : z < 2 ^ (64 * (pps.length + 1)) := by
    have h1 : 2 ^ 256 + P256ADX.p256 < 2 ^ (64 * 5) := by decide
    simpa [pps] using Nat.lt_trans hz_lt_wide h1
  have hhi_lt := productScan_hi_lt [a2, a3, a4, a5] pps h0c (.imm false) (.imm false) hz_lt_320
  obtain ⟨htop, _, _⟩ := htop_if hhi_lt
  have hu5_eq : limbsArg (zs ++ [top]) = z :=
    productScan_to_limbsArg [a2, a3, a4, a5] pps h0c (.imm false) (.imm false) zs top hlen hlo htop
  rw [← hu5_eq] at hid hz_lt_wide hbnds
  exact hk (zs ++ [top]) (by simpa [pps] using hlen)
    ⟨x.val.toNat + 2 ^ 64 * xp.val.toNat, hid⟩ hz_lt_wide hbnds.1

theorem twoStepsP256Red8K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (s0 s1 s2 s3 s4 s5 s6 s7 : Arg Val i64)
    (hbound : limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] ≤
      (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223))
    (k : List (Arg Val i64) → Expr Val Cont rs)
    (hk : ∀ u6, u6.length = 6 →
      (∃ q, 2 ^ 128 * limbsArg u6 =
        limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] + q * P256ADX.p256) →
      limbsArg u6 < 2 ^ 128 * P256ADX.p256 →
      wp Γ Q X (k u6) m) :
    wp Γ Q X (twoStepsP256Red8K s0 s1 s2 s3 s4 s5 s6 s7 k) m := by
  unfold twoStepsP256Red8K
  refine twoStepsP256SetupK_spec s0 s1 _ fun xp h0c xt h0 c0 hmul hadd hh0c => ?_
  let pps : List (Arg Val i64 × Arg Val i64) :=
    [(.imm pow32BV, xp), (s0, .imm P256ADX.p256_3), (xp, .imm P256ADX.p256_3),
     (.imm 0#64, .imm 0#64), (.imm 0#64, .imm 0#64), (.imm 0#64, .imm 0#64)]
  refine productScanRawK_spec [s2, s3, s4, s5, s6, s7] pps h0c (.imm false) (.imm false) _
    fun zs h' c' o' hlen hraw => ?_
  have hxs_split : limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] =
      s0.val.toNat + 2 ^ 64 * s1.val.toNat + 2 ^ 128 * limbsArg [s2, s3, s4, s5, s6, s7] := by
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hpps_ev : WS.eval WS.bound64 ((pairVals pps).map fun p : Nat × Nat => p.1 * p.2) =
      2 ^ 32 * xp.val.toNat + 2 ^ 64 * (P256ADX.p3 * s0.val.toNat) +
        2 ^ 128 * (P256ADX.p3 * xp.val.toNat) := by
    have hpow32 : (Arg.imm pow32BV : Arg Val i64).val.toNat = 2 ^ 32 := by decide
    have hp3 : (Arg.imm P256ADX.p256_3 : Arg Val i64).val.toNat = P256ADX.p3 := by decide
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    dsimp only [pps]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil, hpow32, hp3, h0]
    change 2 ^ 32 * xp.val.toNat + 2 ^ 64 * (s0.val.toNat * P256ADX.p3 +
      2 ^ 64 * (xp.val.toNat * P256ADX.p3 +
        2 ^ 64 * (0 * 0 + 2 ^ 64 * (0 * 0 + 2 ^ 64 * (0 * 0 + 2 ^ 64 * 0))))) = _
    grind
  let z := limbsArg ([s2, s3, s4, s5, s6, s7].take pps.length) + h0c.val.toNat +
    (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
    WS.eval WS.bound64 ((pairVals pps).map fun p : Nat × Nat => p.1 * p.2)
  have hz_eq : z = limbsArg [s2, s3, s4, s5, s6, s7] + (h0.toNat + c0.toNat) +
      2 ^ 32 * xp.val.toNat + 2 ^ 64 * (P256ADX.p3 * s0.val.toNat) +
      2 ^ 128 * (P256ADX.p3 * xp.val.toNat) := by
    have htake : ([s2, s3, s4, s5, s6, s7] : List (Arg Val i64)).take pps.length =
        [s2, s3, s4, s5, s6, s7] := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    dsimp only [z]
    rw [htake, hh0c, hf, hpps_ev]; omega
  have hid := P256ADX.two_steps_p256_identity hxs_split hmul hadd hz_eq
  have hz_lt_mid : z < 2 ^ 128 * P256ADX.p256 :=
    (P256ADX.two_steps_p256_bounds s0.val.isLt xp.val.isLt hid).2.2 hbound
  have hz_lt_384 : z < 2 ^ (64 * pps.length) := by
    have h1 : 2 ^ 128 * P256ADX.p256 < 2 ^ (64 * 6) := by decide
    simpa [pps] using Nat.lt_trans hz_lt_mid h1
  have hu6_eq : limbsArg zs = z :=
    productScanRaw_to_limbsArg [s2, s3, s4, s5, s6, s7] pps h0c (.imm false) (.imm false)
      zs h' c' o' hraw hz_lt_384
  rw [← hu6_eq] at hid hz_lt_mid
  exact hk zs hlen ⟨s0.val.toNat + 2 ^ 64 * xp.val.toNat, hid⟩ hz_lt_mid

theorem mul2x4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 y0 y1 y2 y3 : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 →
      Expr Val Cont rs)
    (hk : ∀ r0 r1 a2 a3 a4 a5,
      limbsArg [r0, r1, a2, a3, a4, a5] = limbsArg [x0, x1] * limbsArg [y0, y1, y2, y3] →
      wp Γ Q X (k r0 r1 a2 a3 a4 a5) m) :
    wp Γ Q X (mul2x4K x0 x1 y0 y1 y2 y3 k) m := by
  unfold mul2x4K
  let pps0 : List (Arg Val i64 × Arg Val i64) := [(y0, x0), (y1, x0), (y2, x0), (y3, x0)]
  refine productScanK_spec [] pps0 (.imm 0#64) (.imm false) (.imm false) _
    fun row0 t4 _ _ hlen0 hlo0 _ htop0_if => ?_
  obtain ⟨r0, t1, t2, t3, rfl⟩ := list4_arg_eq hlen0
  have hpps0_ev : WS.eval WS.bound64 ((pairVals pps0).map fun p : Nat × Nat => p.1 * p.2) =
      limbsArg [y0, y1, y2, y3] * x0.val.toNat := by
    dsimp only [pps0]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil,
      limbsArg_cons, limbsArg_nil]
    change y0.val.toNat * x0.val.toNat + 2 ^ 64 * (y1.val.toNat * x0.val.toNat +
      2 ^ 64 * (y2.val.toNat * x0.val.toNat + 2 ^ 64 * (y3.val.toNat * x0.val.toNat + 0))) = _
    grind
  have hrow0_lt : limbsArg (([] : List (Arg Val i64)).take pps0.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps0).map fun p : Nat × Nat => p.1 * p.2) <
      2 ^ (64 * (pps0.length + 1)) := by
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    simp only [List.take_nil, limbsArg_nil, h0, hf, Nat.zero_add, hpps0_ev]
    change limbsArg [y0, y1, y2, y3] * x0.val.toNat < 2 ^ (64 * 5)
    rw [← pow2_256_mul_64]
    exact Nat.mul_lt_mul_of_lt_of_lt (limbsArg4_lt y0 y1 y2 y3) x0.val.isLt
  obtain ⟨htop0, _, _⟩ := htop0_if (productScan_hi_lt [] pps0 _ _ _ hrow0_lt)
  have hrow0_eq : limbsArg [r0, t1, t2, t3, t4] = limbsArg [y0, y1, y2, y3] * x0.val.toNat := by
    have h := productScan_to_limbsArg [] pps0 (.imm 0#64) (.imm false) (.imm false)
      [r0, t1, t2, t3] t4 hlen0 hlo0 htop0
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    simpa [h0, hf, hpps0_ev] using h
  let pps1 : List (Arg Val i64 × Arg Val i64) := [(y0, x1), (y1, x1), (y2, x1), (y3, x1)]
  refine productScanK_spec [t1, t2, t3, t4] pps1 (.imm 0#64) (.imm false) (.imm false) _
    fun row1 a5 _ _ hlen1 hlo1 _ htop1_if => ?_
  obtain ⟨r1, a2, a3, a4, rfl⟩ := list4_arg_eq hlen1
  have hpps1_ev : WS.eval WS.bound64 ((pairVals pps1).map fun p : Nat × Nat => p.1 * p.2) =
      limbsArg [y0, y1, y2, y3] * x1.val.toNat := by
    dsimp only [pps1]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil,
      limbsArg_cons, limbsArg_nil]
    change y0.val.toNat * x1.val.toNat + 2 ^ 64 * (y1.val.toNat * x1.val.toNat +
      2 ^ 64 * (y2.val.toNat * x1.val.toNat + 2 ^ 64 * (y3.val.toNat * x1.val.toNat + 0))) = _
    grind
  have hrow1_lt : limbsArg ([t1, t2, t3, t4].take pps1.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps1).map fun p : Nat × Nat => p.1 * p.2) <
      2 ^ (64 * (pps1.length + 1)) := by
    have htake : ([t1, t2, t3, t4] : List (Arg Val i64)).take pps1.length = [t1, t2, t3, t4] := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    rw [htake, h0, hf, hpps1_ev]
    simp only [Nat.add_zero]
    change limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat < 2 ^ (64 * 5)
    have ht : limbsArg [t1, t2, t3, t4] < 2 ^ 256 := limbsArg4_lt t1 t2 t3 t4
    have hy : limbsArg [y0, y1, y2, y3] < 2 ^ 256 := limbsArg4_lt y0 y1 y2 y3
    have hmul : limbsArg [y0, y1, y2, y3] * x1.val.toNat ≤ 2 ^ 256 * x1.val.toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hy)
    have hsum : limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat <
        2 ^ 256 * (x1.val.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 ^ 256 * x1.val.toNat)]
      exact Nat.add_lt_add_of_lt_of_le ht hmul
    rw [← pow2_256_mul_64]
    exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_left _ x1.val.isLt)
  obtain ⟨htop1, _, _⟩ := htop1_if (productScan_hi_lt [t1, t2, t3, t4] pps1 _ _ _ hrow1_lt)
  have hrow1_eq : limbsArg [r1, a2, a3, a4, a5] =
      limbsArg [t1, t2, t3, t4] + limbsArg [y0, y1, y2, y3] * x1.val.toNat := by
    have h := productScan_to_limbsArg [t1, t2, t3, t4] pps1 (.imm 0#64) (.imm false) (.imm false)
      [r1, a2, a3, a4] a5 hlen1 hlo1 htop1
    have htake : ([t1, t2, t3, t4] : List (Arg Val i64)).take pps1.length = [t1, t2, t3, t4] := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    simpa [htake, h0, hf, hpps1_ev] using h
  refine hk r0 r1 a2 a3 a4 a5 ?_
  simp only [limbsArg_cons, limbsArg_nil] at hrow0_eq hrow1_eq ⊢
  grind

theorem addMul2x4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 : Arg Val i64)
    (hu : limbsArg [u0, u1, u2, u3, u4] < P256ADX.p256 + P256ADX.p256)
    (hy : limbsArg [y0, y1, y2, y3] < P256ADX.p256)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 →
      Expr Val Cont rs)
    (hk : ∀ v0 v1 b2 b3 b4 b5,
      limbsArg [v0, v1, b2, b3, b4, b5] =
        limbsArg [u0, u1, u2, u3, u4] + limbsArg [x2, x3] * limbsArg [y0, y1, y2, y3] →
      wp Γ Q X (k v0 v1 b2 b3 b4 b5) m) :
    wp Γ Q X (addMul2x4K u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 k) m := by
  unfold addMul2x4K
  let pps2 : List (Arg Val i64 × Arg Val i64) :=
    [(y0, x2), (y1, x2), (y2, x2), (y3, x2), (.imm 0#64, .imm 0#64)]
  refine productScanRawK_spec [u0, u1, u2, u3, u4] pps2 (.imm 0#64) (.imm false) (.imm false) _
    fun row2 h2 c2 o2 hlen2 hraw2 => ?_
  obtain ⟨v0, q1, q2, q3, q4, rfl⟩ := list5_arg_eq hlen2
  have hpps2_ev : WS.eval WS.bound64 ((pairVals pps2).map fun p : Nat × Nat => p.1 * p.2) =
      limbsArg [y0, y1, y2, y3] * x2.val.toNat := by
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    dsimp only [pps2]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil, h0,
      limbsArg_cons, limbsArg_nil]
    change y0.val.toNat * x2.val.toNat + 2 ^ 64 * (y1.val.toNat * x2.val.toNat +
      2 ^ 64 * (y2.val.toNat * x2.val.toNat + 2 ^ 64 * (y3.val.toNat * x2.val.toNat +
        2 ^ 64 * (0 * 0 + 0)))) = _
    grind
  have hrow2_lt : limbsArg ([u0, u1, u2, u3, u4].take pps2.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps2).map fun p : Nat × Nat => p.1 * p.2) <
      2 ^ (64 * pps2.length) := by
    have htake : ([u0, u1, u2, u3, u4] : List (Arg Val i64)).take pps2.length =
        [u0, u1, u2, u3, u4] := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    rw [htake, h0, hf, hpps2_ev]
    simp only [Nat.add_zero]
    change limbsArg [u0, u1, u2, u3, u4] + limbsArg [y0, y1, y2, y3] * x2.val.toNat < 2 ^ (64 * 5)
    have hmul : limbsArg [y0, y1, y2, y3] * x2.val.toNat ≤ (P256ADX.p256 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (Nat.le_pred_of_lt hy) (Nat.le_pred_of_lt x2.val.isLt)
    have hconst : (P256ADX.p256 + P256ADX.p256) + (P256ADX.p256 - 1) * (2 ^ 64 - 1) ≤
        2 ^ (64 * 5) := by decide
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le hu hmul) hconst
  have hrow2_eq : limbsArg [v0, q1, q2, q3, q4] =
      limbsArg [u0, u1, u2, u3, u4] + limbsArg [y0, y1, y2, y3] * x2.val.toNat := by
    have h := productScanRaw_to_limbsArg [u0, u1, u2, u3, u4] pps2
      (.imm 0#64) (.imm false) (.imm false) [v0, q1, q2, q3, q4] h2 c2 o2 hraw2 hrow2_lt
    have htake : ([u0, u1, u2, u3, u4] : List (Arg Val i64)).take pps2.length =
        [u0, u1, u2, u3, u4] := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    simpa [htake, h0, hf, hpps2_ev] using h
  let pps3 : List (Arg Val i64 × Arg Val i64) := [(y0, x3), (y1, x3), (y2, x3), (y3, x3)]
  refine productScanK_spec [q1, q2, q3, q4] pps3 (.imm 0#64) (.imm false) (.imm false) _
    fun row3 b5 _ _ hlen3 hlo3 _ htop3_if => ?_
  obtain ⟨v1, b2, b3, b4, rfl⟩ := list4_arg_eq hlen3
  have hpps3_ev : WS.eval WS.bound64 ((pairVals pps3).map fun p : Nat × Nat => p.1 * p.2) =
      limbsArg [y0, y1, y2, y3] * x3.val.toNat := by
    dsimp only [pps3]
    simp only [pairVals_cons, pairVals_nil, List.map_cons, List.map_nil,
      limbsArg_cons, limbsArg_nil]
    change y0.val.toNat * x3.val.toNat + 2 ^ 64 * (y1.val.toNat * x3.val.toNat +
      2 ^ 64 * (y2.val.toNat * x3.val.toNat + 2 ^ 64 * (y3.val.toNat * x3.val.toNat + 0))) = _
    grind
  have hrow3_lt : limbsArg ([q1, q2, q3, q4].take pps3.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps3).map fun p : Nat × Nat => p.1 * p.2) <
      2 ^ (64 * (pps3.length + 1)) := by
    have htake : ([q1, q2, q3, q4] : List (Arg Val i64)).take pps3.length = [q1, q2, q3, q4] := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    rw [htake, h0, hf, hpps3_ev]
    simp only [Nat.add_zero]
    change limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat < 2 ^ (64 * 5)
    have hq : limbsArg [q1, q2, q3, q4] < 2 ^ 256 := limbsArg4_lt q1 q2 q3 q4
    have hy' : limbsArg [y0, y1, y2, y3] < 2 ^ 256 := Nat.lt_trans hy P256ADX.p256_lt_pow256
    have hmul : limbsArg [y0, y1, y2, y3] * x3.val.toNat ≤ 2 ^ 256 * x3.val.toNat :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hy')
    have hsum : limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat <
        2 ^ 256 * (x3.val.toNat + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (2 ^ 256 * x3.val.toNat)]
      exact Nat.add_lt_add_of_lt_of_le hq hmul
    rw [← pow2_256_mul_64]
    exact Nat.lt_of_lt_of_le hsum (Nat.mul_le_mul_left _ x3.val.isLt)
  obtain ⟨htop3, _, _⟩ := htop3_if (productScan_hi_lt [q1, q2, q3, q4] pps3 _ _ _ hrow3_lt)
  have hrow3_eq : limbsArg [v1, b2, b3, b4, b5] =
      limbsArg [q1, q2, q3, q4] + limbsArg [y0, y1, y2, y3] * x3.val.toNat := by
    have h := productScan_to_limbsArg [q1, q2, q3, q4] pps3 (.imm 0#64) (.imm false) (.imm false)
      [v1, b2, b3, b4] b5 hlen3 hlo3 htop3
    have htake : ([q1, q2, q3, q4] : List (Arg Val i64)).take pps3.length = [q1, q2, q3, q4] := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    simpa [htake, h0, hf, hpps3_ev] using h
  refine hk v0 v1 b2 b3 b4 b5 ?_
  simp only [limbsArg_cons, limbsArg_nil] at hrow2_eq hrow3_eq ⊢
  grind

theorem condSubP256K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (w5 : List (Arg Val i64)) (hlen : w5.length = 5)
    (hlt : limbsArg w5 < 2 ^ 256 + P256ADX.p256)
    (k : List (BitVec 64) → Expr Val Cont rs)
    (hk : ∀ out4 : List (BitVec 64), out4.length = 4 →
      limbsVal out4 % P256ADX.p256 = limbsArg w5 % P256ADX.p256 →
      (limbsArg w5 < P256ADX.p256 + P256ADX.p256 → limbsVal out4 < P256ADX.p256) →
      wp Γ Q X (k out4) m) :
    wp Γ Q X (condSubP256K w5 k) m := by
  unfold condSubP256K
  have h256 : P256ADX.p256 < 2 ^ (64 * 4) := P256ADX.p256_lt_pow256
  have hsub_lt : limbsArg w5 < P256ADX.p256 + 2 ^ (64 * 4) := by
    rw [Nat.add_comm]; exact hlt
  refine condSubK_val_spec 4 w5
    [.imm P256ADX.p256_0, .imm P256ADX.p256_1, .imm P256ADX.p256_2, .imm P256ADX.p256_3,
     .imm 0#64]
    (by omega) (by simp [hlen]) (by rw [limbsArg_p256_5]; exact h256)
    (by rw [limbsArg_p256_5]; exact hsub_lt) k fun out4 hout hval => ?_
  rw [limbsArg_p256_5] at hval
  refine hk out4 hout ?_ ?_
  · split at hval
    · rw [hval]
    · rename_i hge
      have hge' : P256ADX.p256 ≤ limbsArg w5 := Nat.le_of_not_lt hge
      have heq : limbsArg w5 = limbsVal out4 + P256ADX.p256 := by
        rw [hval, Nat.sub_add_cancel hge']
      rw [heq, Nat.add_mod_right]
  · intro h2p
    split at hval
    · rwa [hval]
    · rename_i hge
      rw [hval]
      exact Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) h2p

private theorem sqr4_offdiag_poly_lt {B : Nat} (hB : 4 ≤ B) :
    let M := (B - 1) * (B - 1)
    M + B * (M + B * (M + M + B * (M + B * M))) < B ^ 6 := by
  intro M
  obtain ⟨k, rfl⟩ : ∃ k, B = k + 1 := ⟨B - 1, by omega⟩
  have hM : M = k * k := by simp [M]
  have hid : M + (k + 1) * (M + (k + 1) * (M + M + (k + 1) * (M + (k + 1) * M))) +
      (k + 1) ^ 5 + 2 * (k + 1) ^ 3 + (k + 1) =
      (k + 1) ^ 6 + (k + 1) ^ 4 + (k + 1) ^ 2 + 1 := by
    rw [hM]
    have hp2 : (k + 1) ^ 2 = (k + 1) * (k + 1) := by rw [Nat.pow_succ, Nat.pow_one]
    have hp3 : (k + 1) ^ 3 = (k + 1) ^ 2 * (k + 1) := Nat.pow_succ _ 2
    have hp4 : (k + 1) ^ 4 = (k + 1) ^ 3 * (k + 1) := Nat.pow_succ _ 3
    have hp5 : (k + 1) ^ 5 = (k + 1) ^ 4 * (k + 1) := Nat.pow_succ _ 4
    have hp6 : (k + 1) ^ 6 = (k + 1) ^ 5 * (k + 1) := Nat.pow_succ _ 5
    grind
  have hB2_le : (k + 1) ^ 2 ≤ (k + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB4_lt : (k + 1) ^ 4 + (k + 1) ^ 2 + 1 < (k + 1) ^ 5 := by
    have h1 : 4 * (k + 1) ^ 4 ≤ (k + 1) * (k + 1) ^ 4 := Nat.mul_le_mul_right _ hB
    have h2 : (k + 1) * (k + 1) ^ 4 = (k + 1) ^ 5 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have h3 : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow 4 (k + 1) (by omega)
    omega
  omega

private theorem sqr4_alg_id {B x0 x1 x2 x3 : Nat} :
    let U := x0 * x1 + B * (x0 * x2 + B * (x0 * x3 + x1 * x2 + B * (x1 * x3 + B * (x2 * x3))))
    B * (2 * U) + (x0 * x0 + B * B * (x1 * x1 + B * B * (x2 * x2 + B * B * (x3 * x3)))) =
      (x0 + B * (x1 + B * (x2 + B * x3))) * (x0 + B * (x1 + B * (x2 + B * x3))) := by
  intro U; dsimp only [U]; grind

theorem sqr4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 →
         Arg Val i64 → Arg Val i64 → Arg Val i64 → Arg Val i64 → Expr Val Cont rs)
    (hk : ∀ s0 s1 s2 s3 s4 s5 s6 s7,
      limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] =
        limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] →
      wp Γ Q X (k s0 s1 s2 s3 s4 s5 s6 s7) m) :
    wp Γ Q X (sqr4K x0 x1 x2 x3 k) m := by
  unfold sqr4K
  refine wp_umulw_mk x1 x2 _ fun l12 h12 hm12 => ?_
  let acc0 : List (Arg Val i64) := [.imm 0#64, .imm 0#64, .var l12, .var h12, .imm 0#64]
  let pps : List (Arg Val i64 × Arg Val i64) :=
    [(x0, x1), (x0, x2), (x0, x3), (x1, x3), (x2, x3)]
  refine productScanK_spec acc0 pps (.imm 0#64) (.imm false) (.imm false) _
    fun off5 o6 _ _ hlen5 hlo5 _ htop5_if => ?_
  let B : Nat := 2 ^ 64
  let U : Nat := x0.val.toNat * x1.val.toNat +
      B * (x0.val.toNat * x2.val.toNat +
        B * (x0.val.toNat * x3.val.toNat + x1.val.toNat * x2.val.toNat +
          B * (x1.val.toNat * x3.val.toNat + B * (x2.val.toNat * x3.val.toNat))))
  have hsum_eq : limbsArg (acc0.take pps.length) +
      (Arg.imm 0#64 : Arg Val i64).val.toNat +
      (Arg.imm false : Arg Val .bool).val.toNat + (Arg.imm false : Arg Val .bool).val.toNat +
      WS.eval WS.bound64 ((pairVals pps).map fun p : Nat × Nat => p.1 * p.2) = U := by
    have htake : acc0.take pps.length = acc0 := rfl
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
    have hl12 : (Arg.var l12 : Arg Val i64).val.toNat = l12.toNat := rfl
    have hh12 : (Arg.var h12 : Arg Val i64).val.toNat = h12.toNat := rfl
    rw [htake, h0, hf]
    dsimp only [acc0, pps, U, B]
    simp only [limbsArg_cons, limbsArg_nil, pairVals_cons, pairVals_nil,
      List.map_cons, List.map_nil, h0, hl12, hh12]
    change (0 + 2 ^ 64 * (0 + 2 ^ 64 * (l12.toNat + 2 ^ 64 * (h12.toNat + 2 ^ 64 * 0)))) +
      0 + 0 + 0 +
      (x0.val.toNat * x1.val.toNat + 2 ^ 64 * (x0.val.toNat * x2.val.toNat +
        2 ^ 64 * (x0.val.toNat * x3.val.toNat + 2 ^ 64 * (x1.val.toNat * x3.val.toNat +
          2 ^ 64 * (x2.val.toNat * x3.val.toNat + 0))))) = _
    generalize (2 : Nat) ^ 64 = Base at hm12 ⊢
    grind
  have hU_lt : U < 2 ^ (64 * (pps.length + 1)) := by
    have h0 : x0.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x0.val.isLt
    have h1 : x1.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x1.val.isLt
    have h2 : x2.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x2.val.isLt
    have h3 : x3.val.toNat ≤ B - 1 := Nat.le_pred_of_lt x3.val.isLt
    let M : Nat := (B - 1) * (B - 1)
    have hle1 : U ≤ M + B * (M + B * (M + M + B * (M + B * M))) := by
      dsimp only [U, M]
      exact Nat.add_le_add (Nat.mul_le_mul h0 h1) (Nat.mul_le_mul_left B
        (Nat.add_le_add (Nat.mul_le_mul h0 h2) (Nat.mul_le_mul_left B
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul h0 h3) (Nat.mul_le_mul h1 h2))
            (Nat.mul_le_mul_left B
              (Nat.add_le_add (Nat.mul_le_mul h1 h3)
                (Nat.mul_le_mul_left B (Nat.mul_le_mul h2 h3))))))))
    have hB_eq : B ^ 6 = 2 ^ (64 * (pps.length + 1)) := by
      dsimp only [B, pps]; exact (Nat.pow_mul 2 64 6).symm
    rw [← hB_eq]
    exact Nat.lt_of_le_of_lt hle1 (sqr4_offdiag_poly_lt (by dsimp only [B]; decide))
  obtain ⟨htop5, _, _⟩ := htop5_if
    (productScan_hi_lt acc0 pps (.imm 0#64) (.imm false) (.imm false) (hsum_eq.symm ▸ hU_lt))
  have hoff_eq : limbsArg (off5 ++ [o6]) = U := by
    rw [productScan_to_limbsArg acc0 pps (.imm 0#64) (.imm false) (.imm false)
      off5 o6 hlen5 hlo5 htop5, hsum_eq]
  have hoff6_len : (off5 ++ [o6]).length = 6 := by simp [hlen5, pps]
  refine addK_spec (off5 ++ [o6]) (off5 ++ [o6]) _ fun dbl6 c6 hdbl_len hdbl => ?_
  have hdbl_eq : limbsArg (dbl6 ++ []) + c6.val.toNat * 2 ^ (64 * 6) = 2 * U := by
    have hadd := WS.add'_correct WS.bound64_pos (argVals (off5 ++ [o6]))
      (argVals (off5 ++ [o6])) 0 (Nat.le_refl _)
    dsimp only at hadd
    rw [hdbl] at hadd
    have h1 := (Prod.mk.inj hadd).1
    have h2 := (Prod.mk.inj hadd).2
    rw [List.append_nil, ← eval_argVals, h1, WS.eval_encode WS.bound64_pos, h2,
      argVals_length, hoff6_len, WS.weight_bound64, Nat.mul_comm (_ / _),
      Nat.mod_add_div, eval_argVals, hoff_eq, Nat.zero_add, ← Nat.two_mul]
  rw [List.append_nil] at hdbl_eq
  refine wp_ofBool_toNat (by decide : 0 < 64) c6 _ fun d7 hd7 => ?_
  dsimp only
  apply addDiagonalK_spec
  intro s8 co hs8_len hs8
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := list8_arg_eq hs8_len
  let accD : List (Arg Val i64) := .imm 0#64 :: (dbl6 ++ [.var d7])
  have haccD_len : accD.length = 8 := by simp [accD, hdbl_len, hoff6_len]
  have haccD_ev : WS.eval (fun _ => 2 ^ 64) ((argVals accD).take 8) = B * (2 * U) := by
    have htake8 : (argVals accD).take 8 = argVals accD :=
      List.take_of_length_le (by simp [haccD_len])
    have hB_def : (fun _ => (2 : Nat) ^ 64) = WS.bound64 := rfl
    rw [htake8, hB_def, eval_argVals]
    dsimp only [accD]
    have h0 : (Arg.imm 0#64 : Arg Val i64).val.toNat = 0 := rfl
    rw [limbsArg_cons, h0, Nat.zero_add, limbsArg_eq_limbsVal, List.map_append,
      limbsVal_append, List.length_map, hdbl_len, hoff6_len, ← limbsArg_eq_limbsVal]
    simp only [List.map_cons, List.map_nil, limbsVal_cons, limbsVal_nil, Nat.mul_zero,
      Nat.add_zero]
    have hd7' : (Arg.var d7 : Arg Val i64).val.toNat = c6.val.toNat := hd7
    rw [hd7', Nat.mul_comm (2 ^ (64 * 6)), hdbl_eq]
  have hdiag_ev : WS.eval (fun _ => 2 ^ 64)
      (WS.diagonal (2 ^ 64) ((argVals [x0, x1, x2, x3]).map fun y => (y, y))) =
      x0.val.toNat * x0.val.toNat + B * B * (x1.val.toNat * x1.val.toNat +
        B * B * (x2.val.toNat * x2.val.toNat + B * B * (x3.val.toNat * x3.val.toNat))) := by
    rw [WS.eval_diagonal (by decide : 0 < 2 ^ 64)]
    dsimp only [B]
    change x0.val.toNat * x0.val.toNat + (2 ^ 64 * 2 ^ 64) *
      (x1.val.toNat * x1.val.toNat + (2 ^ 64 * 2 ^ 64) *
        (x2.val.toNat * x2.val.toNat + (2 ^ 64 * 2 ^ 64) *
          (x3.val.toNat * x3.val.toNat + (2 ^ 64 * 2 ^ 64) * 0))) = _
    omega
  have had := WS.addDiagonal_correct (B := 2 ^ 64) (by decide)
    (argVals accD) (argVals [x0, x1, x2, x3]) 0
  dsimp only at had
  have hf : (Arg.imm false : Arg Val .bool).val.toNat = 0 := rfl
  rw [hf] at hs8
  rw [hs8] at had
  have hs8_enc := (Prod.mk.inj had).1
  have hB_def : (fun _ => (2 : Nat) ^ 64) = WS.bound64 := rfl
  rw [hB_def] at haccD_ev hdiag_ev
  refine hk s0 s1 s2 s3 s4 s5 s6 s7 ?_
  rw [← eval_argVals, hs8_enc, hB_def, WS.eval_encode WS.bound64_pos]
  have hlen4 : 2 * (argVals [x0, x1, x2, x3]).length = 8 := rfl
  rw [hlen4, Nat.zero_add, haccD_ev, hdiag_ev, sqr4_alg_id (B := B)]
  have hlhs : x0.val.toNat + B * (x1.val.toNat + B * (x2.val.toNat + B * x3.val.toNat)) =
      limbsArg [x0, x1, x2, x3] := by
    dsimp only [B]; simp [limbsArg_cons, limbsArg_nil]
  rw [hlhs, WS.weight_bound64]
  have hsq_lt : limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] < 2 ^ (64 * 8) := by
    have hx := limbsArg4_lt x0 x1 x2 x3
    rw [show 64 * 8 = 128 * 4 from rfl, ← pow2_256_mul_256]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hx
  exact Nat.mod_eq_of_lt hsq_lt

/-! ## 2. Register-Core Correctness (`p256MulCoreK_spec` & `p256SqrCoreK_spec`) -/

theorem p256MulCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 y0 y1 y2 y3 : Arg Val i64)
    (hy : limbsArg [y0, y1, y2, y3] < P256ADX.p256)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      (P256ADX.p256R * limbsVal [z0, z1, z2, z3]) % P256ADX.p256 =
        (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % P256ADX.p256 →
      (limbsArg [x0, x1, x2, x3] < P256ADX.p256 →
        limbsVal [z0, z1, z2, z3] < P256ADX.p256 ∧
        limbsVal [z0, z1, z2, z3] =
          P256ADX.p256MontMul (limbsArg [x0, x1, x2, x3]) (limbsArg [y0, y1, y2, y3])) →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256MulCoreK x0 x1 x2 x3 y0 y1 y2 y3 k) m := by
  unfold p256MulCoreK
  refine mul2x4K_spec x0 x1 y0 y1 y2 y3 _ fun r0 r1 a2 a3 a4 a5 hm1 => ?_
  have hb1_tight : limbsArg [r0, r1, a2, a3, a4, a5] ≤
      (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    rw [hm1]
    have hlo : limbsArg [x0, x1] ≤ 2 ^ 128 - 1 := Nat.le_pred_of_lt (limbsArg2_lt x0 x1)
    have hy' : limbsArg [y0, y1, y2, y3] ≤ P256ADX.p256 + 2 ^ 129 - 2 ^ 97 :=
      Nat.le_trans (Nat.le_of_lt hy)
        (by decide : P256ADX.p256 ≤ P256ADX.p256 + 2 ^ 129 - 2 ^ 97)
    have hmul := Nat.mul_le_mul hlo hy'
    rwa [Nat.mul_comm (P256ADX.p256 + 2 ^ 129 - 2 ^ 97)]
  have hb1_wide : limbsArg [r0, r1, a2, a3, a4, a5] ≤
      (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) :=
    Nat.le_trans hb1_tight
      (by decide : (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) ≤
        (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1))
  refine twoStepsP256Red6K_spec r0 r1 a2 a3 a4 a5 hb1_wide _
    fun u5 hu5len ⟨q1, hq1⟩ _ hu5_2p_if => ?_
  have hu5lt : limbsArg u5 < P256ADX.p256 + P256ADX.p256 := hu5_2p_if hb1_tight
  obtain ⟨u0, u1, u2, u3, u4, rfl⟩ := list5_arg_eq hu5len
  refine addMul2x4K_spec u0 u1 u2 u3 u4 x2 x3 y0 y1 y2 y3 hu5lt hy _
    fun v0 v1 b2 b3 b4 b5 hm2 => ?_
  have hb2_wide : limbsArg [v0, v1, b2, b3, b4, b5] ≤
      (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) := by
    rw [hm2]
    have hhi : limbsArg [x2, x3] ≤ 2 ^ 128 - 1 := Nat.le_pred_of_lt (limbsArg2_lt x2 x3)
    have hprod : limbsArg [x2, x3] * limbsArg [y0, y1, y2, y3] ≤
        (2 ^ 128 - 1) * (P256ADX.p256 - 1) :=
      Nat.mul_le_mul hhi (Nat.le_pred_of_lt hy)
    have hconst : (P256ADX.p256 + P256ADX.p256) + (2 ^ 128 - 1) * (P256ADX.p256 - 1) ≤
        (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) := by decide
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hu5lt) hprod) hconst
  refine twoStepsP256Red6K_spec v0 v1 b2 b3 b4 b5 hb2_wide _
    fun w5 hw5len ⟨q2, hq2⟩ hw5_wide hw5_tight_if => ?_
  refine condSubP256K_spec w5 hw5len hw5_wide _ fun out4 hout4 hmod4 hlt4_if => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hout4
  have hx_split : limbsArg [x0, x1, x2, x3] =
      limbsArg [x0, x1] + 2 ^ 128 * limbsArg [x2, x3] := by
    have hB2 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    simp only [limbsArg_cons, limbsArg_nil]; grind
  have hcong_w5 : (P256ADX.p256R * limbsArg w5) % P256ADX.p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % P256ADX.p256 := by
    have hR : P256ADX.p256R = 2 ^ 128 * 2 ^ 128 := by decide
    have h256_eq : P256ADX.p256R * limbsArg w5 =
        limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3] +
          (q1 + 2 ^ 128 * q2) * P256ADX.p256 := by
      rw [hR, Nat.mul_assoc, hq2, hm2, Nat.mul_add, Nat.mul_add, hq1, hm1]
      grind
    rw [h256_eq, Nat.add_mul_mod_self_right]
  have hcong_z : (P256ADX.p256R * limbsVal [z0, z1, z2, z3]) % P256ADX.p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % P256ADX.p256 := by
    calc (P256ADX.p256R * limbsVal [z0, z1, z2, z3]) % P256ADX.p256
        = (P256ADX.p256R * (limbsVal [z0, z1, z2, z3] % P256ADX.p256)) % P256ADX.p256 := by
            rw [Nat.mul_mod_mod]
      _ = (P256ADX.p256R * (limbsArg w5 % P256ADX.p256)) % P256ADX.p256 := by rw [hmod4]
      _ = (P256ADX.p256R * limbsArg w5) % P256ADX.p256 := by rw [Nat.mul_mod_mod]
      _ = (limbsArg [x0, x1, x2, x3] * limbsArg [y0, y1, y2, y3]) % P256ADX.p256 := hcong_w5
  refine hk z0 z1 z2 z3 hcong_z fun hx => ?_
  have hxhi_le : limbsArg [x2, x3] ≤ 2 ^ 128 - 2 ^ 96 + 2 ^ 64 := by
    have hdiv : P256ADX.p256 ≤ 2 ^ 128 * (2 ^ 128 - 2 ^ 96 + 2 ^ 64 + 1) := by decide
    have h1 : 2 ^ 128 * limbsArg [x2, x3] < 2 ^ 128 * (2 ^ 128 - 2 ^ 96 + 2 ^ 64 + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (by rw [hx_split]; exact Nat.le_add_left _ _) hx) hdiv
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h1)
  have hb2_tight : limbsArg [v0, v1, b2, b3, b4, b5] ≤
      (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    rw [hm2]
    have hprod : limbsArg [x2, x3] * limbsArg [y0, y1, y2, y3] ≤
        (2 ^ 128 - 2 ^ 96 + 2 ^ 64) * (P256ADX.p256 - 1) :=
      Nat.mul_le_mul hxhi_le (Nat.le_pred_of_lt hy)
    have hconst : (P256ADX.p256 + P256ADX.p256) +
        (2 ^ 128 - 2 ^ 96 + 2 ^ 64) * (P256ADX.p256 - 1) ≤
        (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by decide
    exact Nat.le_trans (Nat.add_le_add (Nat.le_of_lt hu5lt) hprod) hconst
  have hlt_z : limbsVal [z0, z1, z2, z3] < P256ADX.p256 := hlt4_if (hw5_tight_if hb2_tight)
  exact ⟨hlt_z, P256ADX.mont_eq_of_cong hlt_z hcong_z⟩

theorem p256SqrCoreK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : Arg Val i64)
    (hx : limbsArg [x0, x1, x2, x3] < 2 ^ 256 - 2 ^ 223)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      (P256ADX.p256R * limbsVal [z0, z1, z2, z3]) % P256ADX.p256 =
        (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % P256ADX.p256 →
      limbsVal [z0, z1, z2, z3] < P256ADX.p256 →
      limbsVal [z0, z1, z2, z3] = P256ADX.p256MontSqr (limbsArg [x0, x1, x2, x3]) →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (p256SqrCoreK x0 x1 x2 x3 k) m := by
  unfold p256SqrCoreK
  refine sqr4K_spec x0 x1 x2 x3 _ fun s0 s1 s2 s3 s4 s5 s6 s7 hsq => ?_
  have hb1 : limbsArg [s0, s1, s2, s3, s4, s5, s6, s7] ≤
      (2 ^ 256 - 2 ^ 223) * (2 ^ 256 - 2 ^ 223) := by
    rw [hsq]
    exact Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hx)
  refine twoStepsP256Red8K_spec s0 s1 s2 s3 s4 s5 s6 s7 hb1 _
    fun u6 hu6len ⟨q1, hq1⟩ hu6lt => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, rfl⟩ := list6_arg_eq hu6len
  have hb2_tight : limbsArg [u0, u1, u2, u3, u4, u5] ≤
      (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by
    have hconst : 2 ^ 128 * P256ADX.p256 ≤
        (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) := by decide
    exact Nat.le_trans (Nat.le_of_lt hu6lt) hconst
  have hb2_wide : limbsArg [u0, u1, u2, u3, u4, u5] ≤
      (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1) :=
    Nat.le_trans hb2_tight
      (by decide : (P256ADX.p256 + 2 ^ 129 - 2 ^ 97) * (2 ^ 128 - 1) ≤
        (2 ^ 256 + 2 ^ 129 - 2 ^ 96) * (2 ^ 128 - 1))
  refine twoStepsP256Red6K_spec u0 u1 u2 u3 u4 u5 hb2_wide _
    fun w5 hw5len ⟨q2, hq2⟩ hw5_wide hw5_tight_if => ?_
  refine condSubP256K_spec w5 hw5len hw5_wide _ fun out4 hout4 hmod4 hlt4_if => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hout4
  have hcong_w5 : (P256ADX.p256R * limbsArg w5) % P256ADX.p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % P256ADX.p256 := by
    have hR : P256ADX.p256R = 2 ^ 128 * 2 ^ 128 := by decide
    have h256_eq : P256ADX.p256R * limbsArg w5 =
        limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3] +
          (q1 + 2 ^ 128 * q2) * P256ADX.p256 := by
      rw [hR, Nat.mul_assoc, hq2, Nat.mul_add, hq1, hsq]
      grind
    rw [h256_eq, Nat.add_mul_mod_self_right]
  have hcong_z : (P256ADX.p256R * limbsVal [z0, z1, z2, z3]) % P256ADX.p256 =
      (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % P256ADX.p256 := by
    calc (P256ADX.p256R * limbsVal [z0, z1, z2, z3]) % P256ADX.p256
        = (P256ADX.p256R * (limbsVal [z0, z1, z2, z3] % P256ADX.p256)) % P256ADX.p256 := by
            rw [Nat.mul_mod_mod]
      _ = (P256ADX.p256R * (limbsArg w5 % P256ADX.p256)) % P256ADX.p256 := by rw [hmod4]
      _ = (P256ADX.p256R * limbsArg w5) % P256ADX.p256 := by rw [Nat.mul_mod_mod]
      _ = (limbsArg [x0, x1, x2, x3] * limbsArg [x0, x1, x2, x3]) % P256ADX.p256 := hcong_w5
  have hlt_z : limbsVal [z0, z1, z2, z3] < P256ADX.p256 := hlt4_if (hw5_tight_if hb2_tight)
  exact hk z0 z1 z2 z3 hcong_z hlt_z (P256ADX.mont_eq_of_cong hlt_z hcong_z)

/-! ## 3. Four-Layout Memory Specs (`p256_mul_correct`, `p256_sqr_correct`) & `ModuleOk` -/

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

/-- Unique 4-limb encoding bridge: any `rs : List (BitVec 64)` of length `4` whose `limbsVal`
equals `P256ADX.eval zs` (for `P256ADX.Limbs64 4 zs`) satisfies `bvVals rs = zs`. -/
private theorem bvVals_eq_of_eval_eq {rs : List (BitVec 64)} {zs : List Nat}
    (hrs : rs.length = 4) (hzs : P256ADX.Limbs64 4 zs)
    (hev : limbsVal rs = P256ADX.eval zs) :
    bvVals rs = zs := by
  unfold P256ADX.Limbs64 at hzs
  rw [WS.limbs64_iff_bounded] at hzs
  have h1 := WS.encode_eval_of_bounded (bounded_bvVals rs)
  have h2 := WS.encode_eval_of_bounded hzs.2
  rw [bvVals_length, hrs, eval_bvVals] at h1
  rw [hzs.1] at h2
  unfold P256ADX.eval at hev
  rw [← h1, ← h2, hev]

/-- Normative four-layout correctness of `p256Mul` (`disjoint ∨ out=a ∨ out=b ∨ out=a=b`). -/
theorem p256_mul_correct (Γ : Env) :
    ∀ args m Q X, p256MulSpec args m Q X → Func.spec Γ p256Mul args m Q X :=
  binAllLayouts_prove
    fun out pa pb as bs out0 Rout m Q X has hbs hout0 hBlt hloadA hloadB hm hQ => by
    dsimp only [Func.wp, p256Mul]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine load4K_of_loadVal hbs hloadB fun b0 b1 b2 b3 hB => ?_
    subst hB
    refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
      (.var b0) (.var b1) (.var b2) (.var b3) hBlt _ fun z0 z1 z2 z3 hcong hmont_if => ?_
    refine store4K_spec hout0 hm fun m' hm' => ?_
    wp_unfold
    refine hQ [z0, z1, z2, z3] m' rfl ⟨hcong, fun hAlt => ?_⟩ hm'
    obtain ⟨hlt, hmont⟩ := hmont_if hAlt
    have hpure_limbs := (P256ADX.eval_mul (bvVals [a0, a1, a2, a3]) (bvVals [b0, b1, b2, b3])
      (limbs64_bvVals rfl) (limbs64_bvVals rfl)
      (by unfold P256ADX.eval; rw [eval_bvVals]; exact hBlt)).2.1
    have hpure_mont := P256ADX.eval_mul_mont (bvVals [a0, a1, a2, a3]) (bvVals [b0, b1, b2, b3])
      (limbs64_bvVals rfl) (limbs64_bvVals rfl)
      (by unfold P256ADX.eval; rw [eval_bvVals]; exact hAlt)
      (by unfold P256ADX.eval; rw [eval_bvVals]; exact hBlt)
    unfold P256ADX.eval at hpure_mont
    rw [eval_bvVals, eval_bvVals] at hpure_mont
    exact ⟨hlt, hmont, bvVals_eq_of_eval_eq rfl hpure_limbs (hmont.trans hpure_mont.symm)⟩

/-- Normative two-layout correctness of `p256Sqr` (`disjoint ∨ out=a`). -/
theorem p256_sqr_correct (Γ : Env) :
    ∀ args m Q X, p256SqrSpec args m Q X → Func.spec Γ p256Sqr args m Q X :=
  unaryAllLayouts_prove fun out pa as out0 Rout m Q X has hout0 hAlt hloadA hm hQ => by
    dsimp only [Func.wp, p256Sqr]
    refine load4K_of_loadVal has hloadA fun a0 a1 a2 a3 hA => ?_
    subst hA
    refine p256SqrCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3) hAlt _
      fun z0 z1 z2 z3 hcong hlt hmont => ?_
    refine store4K_spec hout0 hm fun m' hm' => ?_
    wp_unfold
    have hpure_limbs := (P256ADX.eval_sqr (bvVals [a0, a1, a2, a3]) (limbs64_bvVals rfl)
      (by unfold P256ADX.eval; rw [eval_bvVals]; exact hAlt)).2.1
    have hpure_mont := P256ADX.eval_sqr_mont (bvVals [a0, a1, a2, a3]) (limbs64_bvVals rfl)
      (by unfold P256ADX.eval; rw [eval_bvVals]; exact hAlt)
    unfold P256ADX.eval at hpure_mont
    rw [eval_bvVals] at hpure_mont
    exact hQ [z0, z1, z2, z3] m' rfl
      ⟨hcong, hlt, hmont, bvVals_eq_of_eval_eq rfl hpure_limbs (hmont.trans hpure_mont.symm)⟩ hm'

/-- Shared-input aliasing corollary `p256_mul(out, pa, pa)` (`pa = pb`, disjoint `out`). -/
theorem p256_mul_alias_inputs (Γ : Env) (out pa : BitVec 64)
    (as out0 : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (Q : Post []) (X : XPost)
    (has : as.length = 4) (hout0 : out0.length = 4) (hAlt : limbsVal as < P256ADX.p256)
    (hm : (array64 out out0 ⋆ array64 pa as ⋆ R) m)
    (hQ : ∀ rs m', rs.length = 4 → p256MulRel as as rs →
      (array64 out rs ⋆ array64 pa as ⋆ R) m' → Q () m') :
    Func.spec Γ p256Mul (out, pa, pa, ()) m Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, p256Mul]
  refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine load4K_spec a0 a1 a2 a3 (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_spec (.var a0) (.var a1) (.var a2) (.var a3)
    (.var a0) (.var a1) (.var a2) (.var a3) hAlt _ fun z0 z1 z2 z3 hcong hmont_if => ?_
  refine store4K_spec hout0 (R := array64 pa [a0, a1, a2, a3] ⋆ R) (sep_ac hm) fun m' hm' => ?_
  wp_unfold
  obtain ⟨hlt, hmont⟩ := hmont_if hAlt
  have hpure_limbs := (P256ADX.eval_mul (bvVals [a0, a1, a2, a3]) (bvVals [a0, a1, a2, a3])
    (limbs64_bvVals rfl) (limbs64_bvVals rfl)
    (by unfold P256ADX.eval; rw [eval_bvVals]; exact hAlt)).2.1
  have hpure_mont := P256ADX.eval_mul_mont (bvVals [a0, a1, a2, a3]) (bvVals [a0, a1, a2, a3])
    (limbs64_bvVals rfl) (limbs64_bvVals rfl)
    (by unfold P256ADX.eval; rw [eval_bvVals]; exact hAlt)
    (by unfold P256ADX.eval; rw [eval_bvVals]; exact hAlt)
  unfold P256ADX.eval at hpure_mont
  rw [eval_bvVals] at hpure_mont
  exact hQ [z0, z1, z2, z3] m' rfl
    ⟨hcong, fun _ => ⟨hlt, hmont,
      bvVals_eq_of_eval_eq rfl hpure_limbs (hmont.trans hpure_mont.symm)⟩⟩
    (sep_ac hm')

theorem p256Mul_wf : Func.Wf p256Mul := by t_wf_reify
theorem p256Sqr_wf : Func.Wf p256Sqr := by t_wf_reify
theorem p256Module_checkAcyclic : p256Module.checkAcyclic = true := by rfl

/-- Closed `ModuleOk` proof for `p256Module` (`<= std3`). -/
theorem p256_moduleOk : ModuleOk p256Env p256Module :=
  Module.moduleOk_of_checkAcyclic p256Module_checkAcyclic
    (fun f hf => by
      simp only [p256Module, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact p256Mul_wf
      · exact p256Sqr_wf)
    (fun f hf => by
      simp only [p256Module, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact p256_mul_correct p256Env
      · exact p256_sqr_correct p256Env)

/-! ## 4. DOIT Constant-Time Proofs (`fnIsDoitSafe` & `Func.IsCT` Noninterference) -/

theorem p256Mul_doitSafe : fnIsDoitSafe p256MulFn = true := by t_kernel_rfl
theorem p256Sqr_doitSafe : fnIsDoitSafe p256SqrFn = true := by t_kernel_rfl

private theorem load4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs}
    (hm : (array64 p [x0, x1, x2, x3] ⋆ R) m)
    (hk : wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m (tr ++ load4Leak p)) :
    wpGen ObsSem.ct Γ Q X (load4K p k) m tr := by
  unfold load4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, Arg.val, lift2]
  refine ⟨x0, by simpa using loadVal_array64 (i := 0) (by simp) hm, trivial,
    x1, by simpa using loadVal_array64 (i := 1) (by simp) hm, trivial,
    x2, by simpa using loadVal_array64 (i := 2) (by simp) hm, trivial,
    x3, by simpa using loadVal_array64 (i := 3) (by simp) hm, ?_⟩
  change wpGen ObsSem.ct Γ Q X (k x0 x1 x2 x3) m _
  simpa [load4Leak, List.append_assoc] using hk

private theorem store4K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace} {p : BitVec 64}
    {old : List (BitVec 64)} {x0 x1 x2 x3 : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs}
    (hlen : old.length = 4) (hm : (array64 p old ⋆ R) m)
    (hk : ∀ m', (array64 p [x0, x1, x2, x3] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store4Leak p)) :
    wpGen ObsSem.ct Γ Q X (store4K p x0 x1 x2 x3 k) m tr := by
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_bv_eq hlen
  unfold store4K
  simp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe, Ty.hasFloat,
    Bool.not_false, Bool.false_eq_true, ↓reduceIte, vals, lift2, Arg.val]
  obtain ⟨h0, hm⟩ := store_array64 x0 (i := 0) (by simp) hm
  rw [show p + BitVec.ofNat 64 (8 * 0) = p by simp] at h0 hm
  obtain ⟨h1, hm⟩ := store_array64 x1 (i := 1) (by simp) hm
  obtain ⟨h2, hm⟩ := store_array64 x2 (i := 2) (by simp) hm
  obtain ⟨h3, hm⟩ := store_array64 x3 (i := 3) (by simp) hm
  simp only [List.set, show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl,
    show BitVec.ofNat 64 (8 * 2) = 16#64 from rfl,
    show BitVec.ofNat 64 (8 * 3) = 24#64 from rfl] at h1 h2 h3 hm
  refine ⟨h0, trivial, h1, trivial, h2, trivial, h3, ?_⟩
  change wpGen ObsSem.ct Γ Q X k _ _
  simpa [store4Leak, List.append_assoc] using hk _ hm

private theorem twoStepsP256SetupK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x y : Arg Val i64)
    (k : Arg Val i64 → Arg Val i64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ xp h0c, wpGen ObsSem.ct Γ Q X (k xp h0c) m tr) :
    wpGen ObsSem.ct Γ Q X (twoStepsP256SetupK x y k) m tr := by
  simp only [twoStepsP256SetupK, wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe,
    Ty.hasFloat, Bool.not_false, Bool.false_eq_true, ↓reduceIte, i64]
  exact ⟨trivial, trivial, trivial, trivial, hk _ _⟩

private theorem condSubP256K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (w5 : List (Arg Val i64)) (hlen : w5.length = 5)
    (k : List (BitVec 64) → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ out4, out4.length = 4 → wpGen ObsSem.ct Γ Q X (k out4) m tr) :
    wpGen ObsSem.ct Γ Q X (condSubP256K w5 k) m tr :=
  condSubK_len_ct 4 w5 _ (by omega) k hk

private theorem p256MulCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 y0 y1 y2 y3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256MulCoreK x0 x1 x2 x3 y0 y1 y2 y3 k) m tr := by
  unfold p256MulCoreK mul2x4K
  refine productScanK_len_ct _ _ _ _ _ _ fun row0 t4 _ _ hlen0 => ?_
  obtain ⟨r0, t1, t2, t3, rfl⟩ := list4_arg_eq hlen0
  refine productScanK_len_ct _ _ _ _ _ _ fun row1 a5 _ _ hlen1 => ?_
  obtain ⟨r1, a2, a3, a4, rfl⟩ := list4_arg_eq hlen1
  unfold twoStepsP256Red6K
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanK_len_ct _ _ _ _ _ _ fun u4 top1 _ _ hu4 => ?_
  obtain ⟨u0, u1, u2, u3, rfl⟩ := list4_arg_eq hu4
  dsimp only [List.cons_append, List.nil_append, addMul2x4K]
  refine productScanRawK_len_ct _ _ _ _ _ _ fun row2 _ _ _ hlen2 => ?_
  obtain ⟨v0, q1, q2, q3, q4, rfl⟩ := list5_arg_eq hlen2
  refine productScanK_len_ct _ _ _ _ _ _ fun row3 b5 _ _ hlen3 => ?_
  obtain ⟨v1, b2, b3, b4, rfl⟩ := list4_arg_eq hlen3
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanK_len_ct _ _ _ _ _ _ fun w4 top2 _ _ hw4 => ?_
  refine condSubP256K_ct (w4 ++ [top2]) (by simp [hw4]) _ fun out4 hout4 => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hout4
  exact hk z0 z1 z2 z3

private theorem p256SqrCoreK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x0 x1 x2 x3 : Arg Val i64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ z0 z1 z2 z3, wpGen ObsSem.ct Γ Q X (k z0 z1 z2 z3) m tr) :
    wpGen ObsSem.ct Γ Q X (p256SqrCoreK x0 x1 x2 x3 k) m tr := by
  unfold p256SqrCoreK sqr4K
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, productScanK_len_ct _ _ _ _ _ _ fun off5 o6 _ _ _ => ?_⟩
  refine addK_ct _ _ _ fun dbl6 c6 => ?_
  dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, OpCode.isDoitSafe]
  refine ⟨rfl, addDiagonalK_len_ct _ _ _ _ fun s8 _ hs8 => ?_⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := list8_arg_eq hs8
  unfold twoStepsP256Red8K
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanRawK_len_ct _ _ _ _ _ _ fun u6 _ _ _ hu6 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, rfl⟩ := list6_arg_eq hu6
  unfold twoStepsP256Red6K
  refine twoStepsP256SetupK_ct _ _ _ fun _ _ => ?_
  refine productScanK_len_ct _ _ _ _ _ _ fun w4 top2 _ _ hw4 => ?_
  refine condSubP256K_ct (w4 ++ [top2]) (by simp [hw4]) _ fun out4 hout4 => ?_
  obtain ⟨z0, z1, z2, z3, rfl⟩ := list4_bv_eq hout4
  exact hk z0 z1 z2 z3

/-- Full DOIT constant-time contract (`Func.IsCT`) for `p256_mul`: secret limbs never affect
memory addresses, branch directions (0 branches), or executed opcodes. -/
theorem p256Mul_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := P256MulSec)
      Γ p256Mul
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.bs.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2.1 sec.as ⋆ array64 pub.2.2 sec.bs ⋆ sec.R) sec.m)
      p256MulLeak := by
  rintro ⟨out, pa, pb⟩ ⟨as, bs, out0, R, m⟩ tr₀ ⟨has, hbs, hout, hm⟩
  dsimp only at has hbs hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Mul]
  refine load4K_ct (R := array64 out out0 ⋆ array64 pb _ ⋆ R) (sep_ac hm) ?_
  refine load4K_ct (R := array64 out out0 ⋆ array64 pa _ ⋆ R) (sep_ac hm) ?_
  refine p256MulCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout (R := array64 pa _ ⋆ array64 pb _ ⋆ R) (sep_ac hm) fun m' _ => ?_
  dsimp only [wpGen, p256MulLeak]
  simp only [List.append_assoc]

/-- Full DOIT constant-time contract (`Func.IsCT`) for `p256_sqr`: secret limbs never affect
memory addresses, branch directions (0 branches), or executed opcodes. -/
theorem p256Sqr_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := P256SqrSec)
      Γ p256Sqr
      (fun pub _ => (pub.1, pub.2, ()))
      (fun _ sec => sec.m)
      (fun pub sec =>
        sec.as.length = 4 ∧ sec.out0.length = 4 ∧
        (array64 pub.1 sec.out0 ⋆ array64 pub.2 sec.as ⋆ sec.R) sec.m)
      p256SqrLeak := by
  rintro ⟨out, pa⟩ ⟨as, out0, R, m⟩ tr₀ ⟨has, hout, hm⟩
  dsimp only at has hout hm
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, p256Sqr]
  refine load4K_ct (R := array64 out out0 ⋆ R) (sep_ac hm) ?_
  refine p256SqrCoreK_ct _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout (R := array64 pa _ ⋆ R) (sep_ac hm) fun m' _ => ?_
  dsimp only [wpGen, p256SqrLeak]
  simp only [List.append_assoc]

private theorem p256Fe4Any_elim {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (p256Fe4Any p ⋆ R) m) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ (array64 p xs ⋆ R) m := by
  obtain ⟨xs, h1⟩ := sep_ex_l.mp h; obtain ⟨hl, hm⟩ := sep_pure_l.mp h1; exact ⟨xs, hl, hm⟩

private theorem p256Fe4Any_intro {p : BitVec 64} {xs : List (BitVec 64)} {R : Mem 64 → Prop}
    {m : Mem 64} (hlen : xs.length = 4) (h : (array64 p xs ⋆ R) m) : (p256Fe4Any p ⋆ R) m :=
  Std.ExtHashMap.sep_mono (fun _ hm => ⟨xs, hlen, hm⟩) (fun _ hr => hr) h

private theorem p256Mul_ct_core (Γ : WpEnvG LeakTrace)
    {out pa pb : BitVec 64} {as bs out0 : List (BitVec 64)}
    {Ra Rb Rout : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (has : as.length = 4) (hbs : bs.length = 4) (hout : out0.length = 4)
    (hma : (array64 pa as ⋆ Ra) m) (hmb : (array64 pb bs ⋆ Rb) m)
    (hmo : (array64 out out0 ⋆ Rout) m)
    (hk : ∀ rs : List (BitVec 64), ∀ m', rs.length = 4 → (array64 out rs ⋆ Rout) m' →
      Q () m' (tr ++ p256MulLeak (out, pa, pb))) :
    p256Mul.wpGen ObsSem.ct Γ (out, pa, pb, ()) m tr Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4_bv_eq hbs
  dsimp only [Func.wpGen, p256Mul]
  refine load4K_ct hma ?_
  refine load4K_ct hmb ?_
  refine p256MulCoreK_ct _ _ _ _ _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout hmo fun m' hm' => ?_
  dsimp only [wpGen]
  simpa [p256MulLeak, List.append_assoc] using hk [z0, z1, z2, z3] m' rfl hm'

private theorem p256Sqr_ct_core (Γ : WpEnvG LeakTrace)
    {out pa : BitVec 64} {as out0 : List (BitVec 64)}
    {Ra Rout : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (has : as.length = 4) (hout : out0.length = 4)
    (hma : (array64 pa as ⋆ Ra) m) (hmo : (array64 out out0 ⋆ Rout) m)
    (hk : ∀ rs : List (BitVec 64), ∀ m', rs.length = 4 → (array64 out rs ⋆ Rout) m' →
      Q () m' (tr ++ p256SqrLeak (out, pa))) :
    p256Sqr.wpGen ObsSem.ct Γ (out, pa, ()) m tr Q X := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.wpGen, p256Sqr]
  refine load4K_ct hma ?_
  refine p256SqrCoreK_ct _ _ _ _ _ fun z0 z1 z2 z3 => ?_
  refine store4K_ct hout hmo fun m' hm' => ?_
  dsimp only [wpGen]
  simpa [p256SqrLeak, List.append_assoc] using hk [z0, z1, z2, z3] m' rfl hm'

/-- Five-layout aliased DOIT `ObsSem.ct` specification (`disjoint ∨ out=pa ∨ out=pb ∨ out=pa=pb ∨
pa=pb`) for `p256_mul`. -/
theorem p256Mul_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256BinCtSpec args m tr Q X →
      p256Mul.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, pb, ⟨⟩⟩ m tr Q X
    (⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩ | ⟨rfl, rfl, R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩)
  · obtain ⟨out0, hout, hm1⟩ :=
      p256Fe4Any_elim (sep_ac hm : (p256Fe4Any out ⋆ (p256Fe4Any pa ⋆ p256Fe4Any pb ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      p256Fe4Any_elim (sep_ac hm1 : (p256Fe4Any pa ⋆ (array64 out out0 ⋆ p256Fe4Any pb ⋆ R)) m)
    obtain ⟨bs, hbs, hm3⟩ :=
      p256Fe4Any_elim (sep_ac hm2 : (p256Fe4Any pb ⋆ (array64 out out0 ⋆ array64 pa as ⋆ R)) m)
    refine p256Mul_ct_core Γ has hbs hout
      (Ra := array64 pb bs ⋆ array64 out out0 ⋆ R)
      (Rb := array64 out out0 ⋆ array64 pa as ⋆ R)
      (Rout := array64 pa as ⋆ array64 pb bs ⋆ R)
      (sep_ac hm3) hm3 (sep_ac hm3) fun rs m' hrs hm' => hk m' ?_
    have h1 := p256Fe4Any_intro hrs hm'
    have h2 := p256Fe4Any_intro has
      (sep_ac h1 : (array64 pa as ⋆ (p256Fe4Any out ⋆ array64 pb bs ⋆ R)) m')
    have h3 := p256Fe4Any_intro hbs
      (sep_ac h2 : (array64 pb bs ⋆ (p256Fe4Any out ⋆ p256Fe4Any pa ⋆ R)) m')
    exact sep_ac h3
  · obtain ⟨as, has, hm1⟩ :=
      p256Fe4Any_elim (sep_ac hm : (p256Fe4Any out ⋆ (p256Fe4Any pb ⋆ R)) m)
    obtain ⟨bs, hbs, hm2⟩ :=
      p256Fe4Any_elim (sep_ac hm1 : (p256Fe4Any pb ⋆ (array64 out as ⋆ R)) m)
    refine p256Mul_ct_core Γ has hbs has
      (Ra := array64 pb bs ⋆ R) (Rb := array64 out as ⋆ R) (Rout := array64 pb bs ⋆ R)
      (sep_ac hm2) hm2 (sep_ac hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := p256Fe4Any_intro hrs hm'
    have h2 := p256Fe4Any_intro hbs (sep_ac h1 : (array64 pb bs ⋆ (p256Fe4Any out ⋆ R)) m')
    exact sep_ac h2
  · obtain ⟨as, has, hm1⟩ :=
      p256Fe4Any_elim (sep_ac hm : (p256Fe4Any pa ⋆ (p256Fe4Any out ⋆ R)) m)
    obtain ⟨bs, hbs, hm2⟩ :=
      p256Fe4Any_elim (sep_ac hm1 : (p256Fe4Any out ⋆ (array64 pa as ⋆ R)) m)
    refine p256Mul_ct_core Γ has hbs hbs
      (Ra := array64 out bs ⋆ R) (Rb := array64 pa as ⋆ R) (Rout := array64 pa as ⋆ R)
      (sep_ac hm2) hm2 hm2 fun rs m' hrs hm' => hk m' ?_
    have h1 := p256Fe4Any_intro hrs hm'
    have h2 := p256Fe4Any_intro has (sep_ac h1 : (array64 pa as ⋆ (p256Fe4Any out ⋆ R)) m')
    exact sep_ac h2
  · obtain ⟨as, has, hm1⟩ := p256Fe4Any_elim hm
    exact p256Mul_ct_core Γ has has has hm1 hm1 hm1
      fun rs m' hrs hm' => hk m' (p256Fe4Any_intro hrs hm')
  · obtain ⟨out0, hout, hm1⟩ :=
      p256Fe4Any_elim (sep_ac hm : (p256Fe4Any out ⋆ (p256Fe4Any pa ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      p256Fe4Any_elim (sep_ac hm1 : (p256Fe4Any pa ⋆ (array64 out out0 ⋆ R)) m)
    refine p256Mul_ct_core Γ has has hout
      (Ra := array64 out out0 ⋆ R) (Rb := array64 out out0 ⋆ R) (Rout := array64 pa as ⋆ R)
      hm2 hm2 (sep_ac hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := p256Fe4Any_intro hrs hm'
    have h2 := p256Fe4Any_intro has (sep_ac h1 : (array64 pa as ⋆ (p256Fe4Any out ⋆ R)) m')
    exact sep_ac h2

/-- Two-layout aliased DOIT `ObsSem.ct` specification (`disjoint ∨ out=pa`) for `p256_sqr`. -/
theorem p256Sqr_ct_ok (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X, p256UnCtSpec args m tr Q X →
      p256Sqr.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, pa, ⟨⟩⟩ m tr Q X (⟨R, hm, hk⟩ | ⟨rfl, R, hm, hk⟩)
  · obtain ⟨out0, hout, hm1⟩ :=
      p256Fe4Any_elim (sep_ac hm : (p256Fe4Any out ⋆ (p256Fe4Any pa ⋆ R)) m)
    obtain ⟨as, has, hm2⟩ :=
      p256Fe4Any_elim (sep_ac hm1 : (p256Fe4Any pa ⋆ (array64 out out0 ⋆ R)) m)
    refine p256Sqr_ct_core Γ has hout (Ra := array64 out out0 ⋆ R) (Rout := array64 pa as ⋆ R)
      hm2 (sep_ac hm2) fun rs m' hrs hm' => hk m' ?_
    have h1 := p256Fe4Any_intro hrs hm'
    have h2 := p256Fe4Any_intro has (sep_ac h1 : (array64 pa as ⋆ (p256Fe4Any out ⋆ R)) m')
    exact sep_ac h2
  · obtain ⟨as, has, hm1⟩ := p256Fe4Any_elim hm
    exact p256Sqr_ct_core Γ has has hm1 hm1
      fun rs m' hrs hm' => hk m' (p256Fe4Any_intro hrs hm')

end

end LeanQbe.T.Examples.FiatCrypto.P256
