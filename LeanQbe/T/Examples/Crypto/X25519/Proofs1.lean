module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.Rules
public import LeanQbe.T.Native.Arena
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.Crypto.X25519.Program
import LeanQbe.T.FlatLemmas

/-!
# RFC 7748 X25519 Field & Helper Functional Correctness (`Proofs1`)

Defines the `Env` contracts for all 11 functions in `x25519Mod` and proves functional `Func.spec`
correctness (`<= std3`, `0` `sorry`) for:
- `condSubPK`, `canon256K`, `fe_reduce5`
- `sqr4x4RegK` (`10`-`umulw` symmetric squaring), `mul4x4RegK`, `callReduce512K`
- `fe_sqr`, `fe_sqr_n`, `fe_mul_pt`, `fe_mul_a24`, `fe_add_pt`, `fe_sub_pt`, `fe_cswap2`, `fe_inv`
- `clampScalar4K`, `decodeU4K`, `extractBit4K`, `callCswap4K`, `callFeBinPtK`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.ProofUtil LeanQbe.T.Examples.Bignum

/-! ## 1. Function Specifications & Module Environment (`x25519Env`) -/

@[expose] public section

def feReduce5Spec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (u0, u1, u2, u3, u4, ()) m Q _ =>
    u4.toNat < 2 ^ 32 ∧
    ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] = limbsVal [u0, u1, u2, u3, u4] % p25519 →
      limbsVal [r0, r1, r2, r3] < p25519 →
      Q (r0, r1, r2, r3, ()) m

def feSqrSpec : Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (a0, a1, a2, a3, ()) m Q _ =>
    ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] = feSqr (limbsVal [a0, a1, a2, a3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      Q (r0, r1, r2, r3, ()) m

def feSqrNSpec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (a0, a1, a2, a3, n, ()) m Q _ =>
    1 ≤ n.toNat ∧
    ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] = feSqrN (limbsVal [a0, a1, a2, a3]) n.toNat →
      limbsVal [r0, r1, r2, r3] < p25519 →
      Q (r0, r1, r2, r3, ()) m

def feMulPtSpec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (pa, b0, b1, b2, b3, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧ (array64 pa as ⋆ R) m ∧
      ∀ r0 r1 r2 r3 : BitVec 64,
        limbsVal [r0, r1, r2, r3] = feMul (limbsVal as) (limbsVal [b0, b1, b2, b3]) →
        limbsVal [r0, r1, r2, r3] < p25519 →
        Q (r0, r1, r2, r3, ()) m

def feMulA24Spec : Spec [i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (a0, a1, a2, a3, ()) m Q _ =>
    ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] = feMulA24 (limbsVal [a0, a1, a2, a3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      Q (r0, r1, r2, r3, ()) m

def feAddPtSpec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (pa, b0, b1, b2, b3, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧
      limbsVal as < p25519 ∧ limbsVal [b0, b1, b2, b3] < p25519 ∧
      (array64 pa as ⋆ R) m ∧
      ∀ r0 r1 r2 r3 : BitVec 64,
        limbsVal [r0, r1, r2, r3] = feAdd (limbsVal as) (limbsVal [b0, b1, b2, b3]) →
        limbsVal [r0, r1, r2, r3] < p25519 →
        Q (r0, r1, r2, r3, ()) m

def feSubPtSpec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (pa, b0, b1, b2, b3, ()) m Q _ =>
    ∃ (as : List (BitVec 64)) (R : Mem 64 → Prop),
      as.length = 4 ∧
      limbsVal as < p25519 ∧ limbsVal [b0, b1, b2, b3] < p25519 ∧
      (array64 pa as ⋆ R) m ∧
      ∀ r0 r1 r2 r3 : BitVec 64,
        limbsVal [r0, r1, r2, r3] = feSub (limbsVal as) (limbsVal [b0, b1, b2, b3]) →
        limbsVal [r0, r1, r2, r3] < p25519 →
        Q (r0, r1, r2, r3, ()) m

def feCswap2Spec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (swapBit, a0, a1, b0, b1, ()) m Q _ =>
    swapBit.toNat < 2 ∧
    if swapBit.toNat = 1 then Q (b0, b1, a0, a1, ()) m else Q (a0, a1, b0, b1, ()) m

def feInvSpec : Spec [i64, i64, i64, i64, i64] [i64, i64, i64, i64] :=
  fun (tmp, z0, z1, z2, z3, ()) m Q _ =>
    ∃ (tmp0 : List (BitVec 64)) (R : Mem 64 → Prop),
      tmp0.length = 4 ∧ (array64 tmp tmp0 ⋆ R) m ∧
      ∀ (r0 r1 r2 r3 : BitVec 64) (tmp1 : List (BitVec 64)) m',
        tmp1.length = 4 →
        limbsVal [r0, r1, r2, r3] = feInvChain (limbsVal [z0, z1, z2, z3]) →
        limbsVal [r0, r1, r2, r3] < p25519 →
        (array64 tmp tmp1 ⋆ R) m' →
        Q (r0, r1, r2, r3, ()) m'

def x25519ScalarmultSpec : Spec [i64, i64, i64] [] :=
  fun (out, pscalar, pu, ()) m Q _ =>
    ∃ (ss us out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ss.length = 4 ∧ us.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        limbsVal rs = x25519Nat (limbsVal ss) (limbsVal us) →
        limbsVal rs < p25519 →
        (array64 out rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' →
        Q () m'

def x25519BytesEnvSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pu, ulen, pout, olen, ()) m Q _ =>
    ∃ (sBs uBs out0Bs : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧
      uBs.length ≤ maxNativeArenaBytes ∧
      out0Bs.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧
      ulen = BitVec.ofNat 64 uBs.length ∧
      olen = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ sBs.length = 32 ∧ uBs.length = 32 ∧ out0Bs.length = 32) →
        (rc = 1#64 → outBs = x25519Spec sBs uBs) →
        (rc = 0#64 → outBs = out0Bs) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' →
        Q (rc, ()) m'

def x25519Env : Env
  | "fe_reduce5", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feReduce5Spec
  | "fe_sqr", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feSqrSpec
  | "fe_sqr_n", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feSqrNSpec
  | "fe_mul_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feMulPtSpec
  | "fe_mul_a24", [.bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feMulA24Spec
  | "fe_add_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feAddPtSpec
  | "fe_sub_pt", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feSubPtSpec
  | "fe_cswap2", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feCswap2Spec
  | "fe_inv", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64, .bits 64, .bits 64, .bits 64] => feInvSpec
  | "x25519_scalarmult", [.bits 64, .bits 64, .bits 64], [] => x25519ScalarmultSpec
  | "x25519_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      x25519BytesEnvSpec
  | _, _, _ => fun _ _ _ _ => False

end

/-! ## 2. Limb Algebra & Modular Reduction Lemmas -/

public section

local macro "step_limbs" : tactic => `(tactic| (
  repeat (first
    | refine wp_umulw_mk _ _ _ fun _ _ _ => ?_
    | refine wp_addc_mk _ _ _ _ fun _ _ _ => ?_
    | refine wp_subb_mk _ _ _ _ fun _ _ _ => ?_)
  simp only [Arg.val, Bool.toNat_false, Nat.add_zero] at *))

theorem list4_bv_eq {xs : List (BitVec 64)} (h : xs.length = 4) :
    ∃ x0 x1 x2 x3, xs = [x0, x1, x2, x3] := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨x0, x1, x2, x3, rfl⟩

theorem limbsVal5_split (u0 u1 u2 u3 u4 : BitVec 64) :
    limbsVal [u0, u1, u2, u3, u4] = limbsVal [u0, u1, u2, u3] + 2 ^ 256 * u4.toNat := by
  rw [limbsVal5_eq, limbsVal4_eq]
  have hpow : (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256 := by decide
  grind

theorem limbsVal8_split (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) :
    limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
      limbsVal [r0, r1, r2, r3] + 2 ^ 256 * limbsVal [r4, r5, r6, r7] := by
  simp only [limbsVal]
  have hpow : (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) = 2 ^ 256 := by decide
  grind

private theorem pow256_eq_two_p25519_add_38 : (2 : Nat) ^ 256 = 2 * p25519 + 38 := by decide
private theorem pow256_lt_three_p25519 : (2 : Nat) ^ 256 < 3 * p25519 := by decide

theorem mod_p25519_fold256 (L H : Nat) :
    (L + 2 ^ 256 * H) % p25519 = (L + 38 * H) % p25519 := by
  rw [pow256_eq_two_p25519_add_38, Nat.add_mul]
  have hrw : L + (2 * p25519 * H + 38 * H) = (L + 38 * H) + p25519 * (2 * H) := by ac_rfl
  rw [hrw, Nat.add_mul_mod_self_left]

theorem condSubPK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 : BitVec 64,
      limbsVal [r0, r1, r2, r3] =
        (if limbsVal [x0, x1, x2, x3] < p25519 then limbsVal [x0, x1, x2, x3]
         else limbsVal [x0, x1, x2, x3] - p25519) →
      wp Γ Q X (k r0 r1 r2 r3) m) :
    wp Γ Q X (condSubPK x0 x1 x2 x3 k) m := by
  unfold condSubPK
  step_limbs
  rename_i d0 w0 h0 d1 w1 h1 d2 w2 h2 d3 w3 h3
  have hsub := sub4_base (B := 2 ^ 64) h0 h1 h2 h3
  have hp : p0.toNat + 2 ^ 64 * (p1.toNat + 2 ^ 64 * (p2.toNat + 2 ^ 64 * p3.toNat)) = p25519 := by
    simpa [limbsVal4_eq] using limbsVal_p25519
  have hsum : limbsVal [d0, d1, d2, d3] + p25519 =
      limbsVal [x0, x1, x2, x3] + w3.toNat * 2 ^ 256 := by
    rw [limbsVal4_eq, limbsVal4_eq, ← hp,
      show (2 : Nat) ^ 256 = 2 ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 64)) by decide]
    exact hsub
  have hd_lt : limbsVal [d0, d1, d2, d3] < 2 ^ 256 := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hp_lt : p25519 < 2 ^ 256 := by have := two_p25519_lt; omega
  refine select4K_spec w3 x0 x1 x2 x3 d0 d1 d2 d3 _ ?_
  cases w3
  · refine hk d0 d1 d2 d3 ?_
    change limbsVal [d0, d1, d2, d3] + p25519 = limbsVal [x0, x1, x2, x3] + 0 * 2 ^ 256 at hsum
    have hge : ¬ limbsVal [x0, x1, x2, x3] < p25519 := by omega
    simp only [hge, ↓reduceIte]; omega
  · refine hk x0 x1 x2 x3 ?_
    change limbsVal [d0, d1, d2, d3] + p25519 = limbsVal [x0, x1, x2, x3] + 1 * 2 ^ 256 at hsum
    have hlt : limbsVal [x0, x1, x2, x3] < p25519 := by omega
    simp only [hlt, ↓reduceIte]

private theorem condSub_lt2p_eq_mod {X : Nat} (hX : X < 2 * p25519) :
    (if X < p25519 then X else X - p25519) = X % p25519 ∧
    (if X < p25519 then X else X - p25519) < p25519 := by
  split
  · rename_i hlt
    exact ⟨(Nat.mod_eq_of_lt hlt).symm, hlt⟩
  · rename_i hge
    refine ⟨?_, by omega⟩
    have hrw : X = (X - p25519) + p25519 := by omega
    conv => rhs; rw [hrw, Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt (by omega)).symm

theorem canon256K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (x0 x1 x2 x3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      limbsVal [z0, z1, z2, z3] = limbsVal [x0, x1, x2, x3] % p25519 →
      limbsVal [z0, z1, z2, z3] < p25519 →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (canon256K x0 x1 x2 x3 k) m := by
  unfold canon256K
  refine condSubPK_spec x0 x1 x2 x3 _ fun y0 y1 y2 y3 hy => ?_
  refine condSubPK_spec y0 y1 y2 y3 _ fun z0 z1 z2 z3 hz => ?_
  have hx_lt : limbsVal [x0, x1, x2, x3] < 3 * p25519 :=
    Nat.lt_trans (limbsVal4_lt_pow256 x0 x1 x2 x3) pow256_lt_three_p25519
  have hy_lt : limbsVal [y0, y1, y2, y3] < 2 * p25519 := by
    rw [hy]; split <;> omega
  have hy_mod : limbsVal [y0, y1, y2, y3] % p25519 = limbsVal [x0, x1, x2, x3] % p25519 := by
    rw [hy]; split
    · rfl
    · rename_i hge
      have hrw : limbsVal [x0, x1, x2, x3] = (limbsVal [x0, x1, x2, x3] - p25519) + p25519 := by
        omega
      conv => rhs; rw [hrw, Nat.add_mod_right]
  have ⟨hz_mod, hz_lt⟩ := condSub_lt2p_eq_mod hy_lt
  rw [← hz] at hz_mod hz_lt
  exact hk z0 z1 z2 z3 (hz_mod.trans hy_mod) hz_lt

/-! ## 3. Correctness of `fe_reduce5`, `sqr4x4RegK`, `mul4x4RegK`, and Field Operations -/

theorem feReduce5_correct (Γ : Env) :
    ∀ args m Q X, feReduce5Spec args m Q X → Func.spec Γ feReduce5Prog args m Q X := by
  rintro ⟨u0, u1, u2, u3, u4, ⟨⟩⟩ m Q X ⟨hu4, hQ⟩
  dsimp only [Func.spec, Func.wp, feReduce5Prog]
  t_wp_unfold
  have hf0 : (u4 * 38#64).toNat = 38 * u4.toNat := by
    rw [BitVec.toNat_mul, show (38#64 : BitVec 64).toNat = 38 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  refine add4K_spec u0 u1 u2 u3 (u4 * 38#64) 0#64 0#64 0#64 _ fun v0 v1 v2 v3 cv hadd1 => ?_
  t_wp_unfold
  have hf0_limbs : limbsVal [u4 * 38#64, 0#64, 0#64, 0#64] = 38 * u4.toNat := by
    simp [hf0]
  rw [hf0_limbs] at hadd1
  refine add4K_spec v0 v1 v2 v3 (if cv then 38#64 else 0#64) 0#64 0#64 0#64 _
    fun w0 w1 w2 w3 cw hadd2 => ?_
  refine canon256K_spec w0 w1 w2 w3 _ fun r0 r1 r2 r3 hrmod hrlt => ?_
  t_wp_unfold
  refine hQ r0 r1 r2 r3 ?_ hrlt
  rw [hrmod, limbsVal5_split, mod_p25519_fold256]
  have hv_lt : limbsVal [v0, v1, v2, v3] < 2 ^ 256 := limbsVal4_lt_pow256 v0 v1 v2 v3
  have hw_lt : limbsVal [w0, w1, w2, w3] < 2 ^ 256 := limbsVal4_lt_pow256 w0 w1 w2 w3
  have hu_lt : limbsVal [u0, u1, u2, u3] < 2 ^ 256 := limbsVal4_lt_pow256 u0 u1 u2 u3
  have h38_lt : 38 * 2 ^ 32 + 38 < 2 ^ 256 := by decide
  cases cv
  · have hcf : limbsVal [if false then (38 : BitVec 64) else 0, 0#64, 0#64, 0#64] = 0 := by
      simp
    change _ = limbsVal [v0, v1, v2, v3] +
      limbsVal [if false then (38 : BitVec 64) else 0, 0#64, 0#64, 0#64] at hadd2
    rw [hcf, Nat.add_zero] at hadd2
    generalize limbsVal [u0, u1, u2, u3] = U at hadd1 hu_lt ⊢
    generalize limbsVal [v0, v1, v2, v3] = V at hadd1 hadd2 hv_lt
    generalize limbsVal [w0, w1, w2, w3] = W at hadd2 hw_lt ⊢
    generalize (2 : Nat) ^ 256 = M at hadd1 hadd2 hu_lt hv_lt hw_lt h38_lt
    change 0 * M + V = U + 38 * u4.toNat at hadd1
    have hcw : cw = false := by
      cases cw
      · rfl
      · change 1 * M + W = V at hadd2; omega
    subst hcw
    change 0 * M + W = V at hadd2
    have hWU : W = U + 38 * u4.toNat := by omega
    rw [hWU]
  · have hcf : limbsVal [if true then (38 : BitVec 64) else 0, 0#64, 0#64, 0#64] = 38 := by
      simp
    change _ = limbsVal [v0, v1, v2, v3] +
      limbsVal [if true then (38 : BitVec 64) else 0, 0#64, 0#64, 0#64] at hadd2
    rw [hcf] at hadd2
    generalize limbsVal [u0, u1, u2, u3] = U at hadd1 hu_lt ⊢
    generalize limbsVal [v0, v1, v2, v3] = V at hadd1 hadd2 hv_lt
    generalize limbsVal [w0, w1, w2, w3] = W at hadd2 hw_lt ⊢
    have hpM : 2 ^ 256 = 2 * p25519 + 38 := pow256_eq_two_p25519_add_38
    generalize (2 : Nat) ^ 256 = M at hadd1 hadd2 hu_lt hv_lt hw_lt h38_lt hpM
    change 1 * M + V = U + 38 * u4.toNat at hadd1
    have hv_small : V < 38 * 2 ^ 32 := by omega
    have hcw : cw = false := by
      cases cw
      · rfl
      · change 1 * M + W = V + 38 at hadd2; omega
    subst hcw
    change 0 * M + W = V + 38 at hadd2
    have heq : U + 38 * u4.toNat = W + p25519 * 2 := by omega
    rw [heq, Nat.add_mul_mod_self_left]

theorem mul4x4RegK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64,
      limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
        limbsVal [a0, a1, a2, a3] * limbsVal [b0, b1, b2, b3] →
      wp Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m) :
    wp Γ Q X (mul4x4RegK a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold mul4x4RegK
  refine mulRow0K_spec a0 a1 a2 a3 b0 _ fun r0 t1 t2 t3 t4 hr0 => ?_
  refine mulRowAccK_spec a0 a1 a2 a3 b1 t1 t2 t3 t4 _ fun r1 u2 u3 u4 u5 hr1 => ?_
  refine mulRowAccK_spec a0 a1 a2 a3 b2 u2 u3 u4 u5 _ fun r2 v3 v4 v5 v6 hr2 => ?_
  refine mulRowAccK_spec a0 a1 a2 a3 b3 v3 v4 v5 v6 _ fun r3 r4 r5 r6 r7 hr3 => ?_
  refine hk r0 r1 r2 r3 r4 r5 r6 r7 ?_
  have hcomb : ∀ {B A b0 b1 b2 b3 r0 r1 r2 t u v w : Nat},
      r0 + B * t = A * b0 → r1 + B * u = A * b1 + t →
      r2 + B * v = A * b2 + u → w = A * b3 + v →
      r0 + B * (r1 + B * (r2 + B * w)) = A * (b0 + B * (b1 + B * (b2 + B * b3))) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; grind
  simpa [limbsVal4_eq, limbsVal] using hcomb (B := 2 ^ 64) (A := limbsVal [a0, a1, a2, a3])
    (by simpa [limbsVal] using hr0) (by simpa [limbsVal] using hr1)
    (by simpa [limbsVal] using hr2) hr3

private theorem limb2_lt {B x y : Nat} (hx : x < B) (hy : y < B) :
    x + B * y < B * B := by
  have hpos : 1 ≤ B := by omega
  have h1 : B * y ≤ B * (B - 1) := Nat.mul_le_mul_left B (by omega)
  have h2 : B + B * (B - 1) = B * B := by
    rw [show B + B * (B - 1) = B * 1 + B * (B - 1) by simp, ← Nat.mul_add,
      show 1 + (B - 1) = B by omega]
  omega

private theorem limb3_lt {B x y z : Nat} (hx : x < B) (hy : y < B) (hz : z < B) :
    x + B * (y + B * z) < B * (B * B) := by
  have hyz : y + B * z < B * B := limb2_lt hy hz
  have h1 : B * (y + B * z) ≤ B * (B * B - 1) := Nat.mul_le_mul_left B (by omega)
  have hbb : 1 ≤ B * B := Nat.le_trans (by omega : 1 ≤ B) (Nat.le_mul_self B)
  have h2 : B + B * (B * B - 1) = B * (B * B) := by
    rw [show B + B * (B * B - 1) = B * 1 + B * (B * B - 1) by simp, ← Nat.mul_add,
      show 1 + (B * B - 1) = B * B by omega]
  omega

private theorem sqr_off0_eq {B a0 a1 a2 a3 o1 h01 l02 h02 l03 h03 t2 t3 t4 c01 c02 c03 : Nat}
    (ha0 : a0 < B) (ha1 : a1 < B) (ha2 : a2 < B) (ha3 : a3 < B)
    (hm1 : h01 * B + o1 = a1 * a0) (hm2 : h02 * B + l02 = a2 * a0) (hm3 : h03 * B + l03 = a3 * a0)
    (ha01 : c01 * B + t2 = h01 + l02) (ha02 : c02 * B + t3 = h02 + l03 + c01)
    (ha03 : c03 * B + t4 = h03 + c02) :
    o1 + B * (t2 + B * (t3 + B * t4)) = (a1 + B * (a2 + B * a3)) * a0 := by
  have halg : c03 * (B * (B * (B * B))) + (o1 + B * (t2 + B * (t3 + B * t4))) =
      (a1 + B * (a2 + B * a3)) * a0 := by
    calc c03 * (B * (B * (B * B))) + (o1 + B * (t2 + B * (t3 + B * t4)))
        = o1 + B * (t2 + B * (t3 + B * (c03 * B + t4))) := by
          simp only [Nat.mul_add]; ac_rfl
      _ = o1 + B * (t2 + B * ((c02 * B + t3) + B * h03)) := by
          rw [ha03]; simp only [Nat.mul_add]; ac_rfl
      _ = o1 + B * ((c01 * B + t2) + B * (l03 + (h03 * B + h02))) := by
          rw [ha02]; simp only [Nat.mul_add]; ac_rfl
      _ = (h01 * B + o1) + B * ((h02 * B + l02) + B * (h03 * B + l03)) := by
          rw [ha01]; simp only [Nat.mul_add]; ac_rfl
      _ = (a1 + B * (a2 + B * a3)) * a0 := by
          rw [hm1, hm2, hm3]; simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
  have hlt1 : a1 + B * (a2 + B * a3) < B * (B * B) := limb3_lt ha1 ha2 ha3
  have hlt2 : (a1 + B * (a2 + B * a3)) * a0 < B * (B * (B * B)) := by
    calc (a1 + B * (a2 + B * a3)) * a0
        ≤ (a1 + B * (a2 + B * a3)) * B := Nat.mul_le_mul_left _ (Nat.le_of_lt ha0)
      _ < (B * (B * B)) * B := Nat.mul_lt_mul_of_pos_right hlt1 (by omega)
      _ = B * (B * (B * B)) := by ac_rfl
  exact drop_high_carry halg hlt2

private theorem sqr_off1_eq {B a1 a2 a3 t3 t4 l12 h12 l13 h13 u3 v4 u4 v5 u5
    cx0 ox0 cx1 ox1 cx2 : Nat}
    (ha1 : a1 < B) (ha2 : a2 < B) (ha3 : a3 < B)
    (ht3 : t3 < B) (ht4 : t4 < B)
    (hm12 : h12 * B + l12 = a2 * a1) (hm13 : h13 * B + l13 = a3 * a1)
    (hcx0 : cx0 * B + u3 = t3 + l12) (hox0 : ox0 * B + v4 = t4 + h12)
    (hcx1 : cx1 * B + u4 = v4 + l13 + cx0) (hox1 : ox1 * B + v5 = h13 + ox0)
    (hcx2 : cx2 * B + u5 = v5 + cx1) :
    u3 + B * (u4 + B * u5) = (t3 + B * t4) + (a2 + B * a3) * a1 := by
  have halg : (ox1 + cx2) * (B * (B * B)) + (u3 + B * (u4 + B * u5)) =
      (t3 + B * t4) + (a2 + B * a3) * a1 := by
    calc (ox1 + cx2) * (B * (B * B)) + (u3 + B * (u4 + B * u5))
        = u3 + B * (u4 + B * (ox1 * B + (cx2 * B + u5))) := by
          simp only [Nat.add_mul, Nat.mul_add]; ac_rfl
      _ = u3 + B * ((cx1 * B + u4) + B * (ox1 * B + v5)) := by
          rw [hcx2]; simp only [Nat.mul_add]; ac_rfl
      _ = (cx0 * B + u3) + B * (l13 + ((ox0 * B + v4) + h13 * B)) := by
          rw [hcx1, hox1]; simp only [Nat.mul_add]; ac_rfl
      _ = (t3 + B * t4) + ((h12 * B + l12) + B * (h13 * B + l13)) := by
          rw [hcx0, hox0]; simp only [Nat.mul_add]; ac_rfl
      _ = (t3 + B * t4) + (a2 + B * a3) * a1 := by
          rw [hm12, hm13]; simp only [Nat.add_mul]; ac_rfl
  have hlt_t : t3 + B * t4 < B * B := limb2_lt ht3 ht4
  have hlt_a : a2 + B * a3 < B * B := limb2_lt ha2 ha3
  have hlt_m : (a2 + B * a3) * a1 ≤ (B * B) * (B - 1) :=
    Nat.mul_le_mul (Nat.le_of_lt hlt_a) (by omega)
  have hstep : B * B + (B * B) * (B - 1) = B * (B * B) := by
    rw [show B * B + (B * B) * (B - 1) = (B * B) * 1 + (B * B) * (B - 1) by simp,
      ← Nat.mul_add, show 1 + (B - 1) = B by omega]; ac_rfl
  exact drop_high_carry halg (by omega)

private theorem sqr_off2_eq {B a2 a3 u5 l23 h23 w5 w6 c23 c24 : Nat}
    (ha2 : a2 < B) (ha3 : a3 < B) (hu5 : u5 < B)
    (hm23 : h23 * B + l23 = a3 * a2)
    (hc23 : c23 * B + w5 = u5 + l23) (hc24 : c24 * B + w6 = h23 + c23) :
    w5 + B * w6 = u5 + a3 * a2 := by
  have halg : c24 * (B * B) + (w5 + B * w6) = u5 + a3 * a2 := by grind
  have hmul : a3 * a2 ≤ B * (B - 1) := Nat.mul_le_mul (Nat.le_of_lt ha3) (by omega)
  have hstep : B + B * (B - 1) = B * B := by
    rw [show B + B * (B - 1) = B * 1 + B * (B - 1) by simp, ← Nat.mul_add,
      show 1 + (B - 1) = B by omega]
  exact drop_high_carry halg (by omega)

private theorem sqr_dbl_eq {B o1 t2 u3 u4 w5 w6 d1 d2 d3 d4 d5 d6 d7
    dc1 dc2 dc3 dc4 dc5 dc6 dc7 : Nat}
    (hB : 1 < B) (hdc6 : dc6 ≤ 1)
    (h1 : dc1 * B + d1 = o1 + o1) (h2 : dc2 * B + d2 = t2 + t2 + dc1)
    (h3 : dc3 * B + d3 = u3 + u3 + dc2) (h4 : dc4 * B + d4 = u4 + u4 + dc3)
    (h5 : dc5 * B + d5 = w5 + w5 + dc4) (h6 : dc6 * B + d6 = w6 + w6 + dc5)
    (h7 : dc7 * B + d7 = dc6) :
    d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * d7))))) =
      2 * (o1 + B * (t2 + B * (u3 + B * (u4 + B * (w5 + B * w6))))) := by
  have hdc7 : dc7 = 0 := by
    cases dc7 with
    | zero => rfl
    | succ k =>
      have : B ≤ (k + 1) * B := Nat.le_mul_of_pos_left _ (by omega)
      omega
  subst hdc7
  grind

private theorem add7_chain {B d1 d2 d3 d4 d5 d6 d7 y1 y2 y3 y4 y5 y6 y7
    r1 r2 r3 r4 r5 r6 r7 ac1 ac2 ac3 ac4 ac5 ac6 ac7 : Nat}
    (ha1 : ac1 * B + r1 = d1 + y1) (ha2 : ac2 * B + r2 = d2 + y2 + ac1)
    (ha3 : ac3 * B + r3 = d3 + y3 + ac2) (ha4 : ac4 * B + r4 = d4 + y4 + ac3)
    (ha5 : ac5 * B + r5 = d5 + y5 + ac4) (ha6 : ac6 * B + r6 = d6 + y6 + ac5)
    (ha7 : ac7 * B + r7 = d7 + y7 + ac6) :
    ac7 * (B * (B * (B * (B * (B * (B * B)))))) +
      (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7)))))) =
      (d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * d7)))))) +
      (y1 + B * (y2 + B * (y3 + B * (y4 + B * (y5 + B * (y6 + B * y7)))))) := by
  grind

private theorem diag4_sum {B r0 s0h s1l s1h s2l s2h s3l s3h p0 p1 p2 p3 : Nat}
    (h0 : s0h * B + r0 = p0) (h1 : s1h * B + s1l = p1)
    (h2 : s2h * B + s2l = p2) (h3 : s3h * B + s3l = p3) :
    r0 + B * (s0h + B * (s1l + B * (s1h + B * (s2l + B * (s2h + B * (s3l + B * s3h)))))) =
      p0 + B * B * (p1 + B * B * (p2 + B * B * p3)) := by
  have e3 : s3l + B * s3h = p3 := by rw [Nat.mul_comm B s3h, Nat.add_comm]; exact h3
  rw [e3]
  have e2 : s2l + B * (s2h + B * p3) = p2 + B * B * p3 := by
    rw [Nat.mul_add, ← Nat.add_assoc, show s2l + B * s2h = s2h * B + s2l by ac_rfl, h2]; ac_rfl
  rw [e2]
  have e1 : s1l + B * (s1h + B * (p2 + B * B * p3)) = p1 + B * B * (p2 + B * B * p3) := by
    rw [Nat.mul_add, ← Nat.add_assoc, show s1l + B * s1h = s1h * B + s1l by ac_rfl, h1]; ac_rfl
  rw [e1]
  rw [Nat.mul_add, ← Nat.add_assoc, show r0 + B * s0h = s0h * B + r0 by ac_rfl, h0]; ac_rfl

private theorem poly4_sq (B a0 a1 a2 a3 : Nat) :
    (a0 * a0 + B * B * (a1 * a1 + B * B * (a2 * a2 + B * B * (a3 * a3)))) +
      B * (2 * (a0 * (a1 + B * (a2 + B * a3)) + B * B * (a1 * (a2 + B * a3)) +
        B * B * (B * B) * (a2 * a3))) =
      (a0 + B * (a1 + B * (a2 + B * a3))) * (a0 + B * (a1 + B * (a2 + B * a3))) := by
  have sq2 : ∀ x y : Nat,
      (x + B * y) * (x + B * y) = x * x + B * (2 * (x * y)) + B * B * (y * y) := by
    intro x y; simp only [Nat.two_mul, Nat.mul_add, Nat.add_mul]; ac_rfl
  rw [sq2 a0 (a1 + B * (a2 + B * a3)), sq2 a1 (a2 + B * a3), sq2 a2 a3]
  simp only [Nat.mul_add, ← Nat.mul_assoc]
  ac_rfl

private theorem sqr_diag_combine {B a0 a1 a2 a3 d1 d2 d3 d4 d5 d6 d7
    r0 s0h s1l s1h s2l s2h s3l s3h r1 r2 r3 r4 r5 r6 r7
    ac1 ac2 ac3 ac4 ac5 ac6 ac7 offVal : Nat}
    (hoff : offVal =
      a0 * (a1 + B * (a2 + B * a3)) + B * B * (a1 * (a2 + B * a3)) + B * B * (B * B) * (a2 * a3))
    (hdbl : d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * d7))))) = 2 * offVal)
    (hs0 : s0h * B + r0 = a0 * a0) (hs1 : s1h * B + s1l = a1 * a1)
    (hs2 : s2h * B + s2l = a2 * a2) (hs3 : s3h * B + s3l = a3 * a3)
    (ha1 : ac1 * B + r1 = d1 + s0h) (ha2 : ac2 * B + r2 = d2 + s1l + ac1)
    (ha3 : ac3 * B + r3 = d3 + s1h + ac2) (ha4 : ac4 * B + r4 = d4 + s2l + ac3)
    (ha5 : ac5 * B + r5 = d5 + s2h + ac4) (ha6 : ac6 * B + r6 = d6 + s3l + ac5)
    (ha7 : ac7 * B + r7 = d7 + s3h + ac6) :
    ac7 * (B * (B * (B * (B * (B * (B * (B * B))))))) +
      (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))))) =
      (a0 + B * (a1 + B * (a2 + B * a3))) * (a0 + B * (a1 + B * (a2 + B * a3))) := by
  have hchain := add7_chain ha1 ha2 ha3 ha4 ha5 ha6 ha7
  have hdiag := diag4_sum hs0 hs1 hs2 hs3
  calc ac7 * (B * (B * (B * (B * (B * (B * (B * B))))))) +
        (r0 + B * (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7)))))))
      = r0 + B * (ac7 * (B * (B * (B * (B * (B * (B * B)))))) +
          (r1 + B * (r2 + B * (r3 + B * (r4 + B * (r5 + B * (r6 + B * r7))))))) := by
        simp only [Nat.mul_add]; ac_rfl
    _ = r0 + B * ((d1 + B * (d2 + B * (d3 + B * (d4 + B * (d5 + B * (d6 + B * d7)))))) +
          (s0h + B * (s1l + B * (s1h + B * (s2l + B * (s2h + B * (s3l + B * s3h))))))) := by
        rw [hchain]
    _ = (r0 + B * (s0h + B * (s1l + B * (s1h + B * (s2l + B * (s2h + B * (s3l + B * s3h))))))) +
          B * (2 * offVal) := by
        rw [hdbl, Nat.mul_add]; ac_rfl
    _ = (a0 + B * (a1 + B * (a2 + B * a3))) * (a0 + B * (a1 + B * (a2 + B * a3))) := by
        rw [hdiag, hoff, poly4_sq]

theorem sqr4x4RegK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (a0 a1 a2 a3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64,
      limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
        limbsVal [a0, a1, a2, a3] * limbsVal [a0, a1, a2, a3] →
      wp Γ Q X (k r0 r1 r2 r3 r4 r5 r6 r7) m) :
    wp Γ Q X (sqr4x4RegK a0 a1 a2 a3 k) m := by
  unfold sqr4x4RegK
  step_limbs
  rename_i o1 h01 hm1 l02 h02 hm2 t2 c01 ha01 l03 h03 hm3 t3 c02 ha02 t4 c03 ha03
    l12 h12 hm12 u3 cx0 hcx0 l13 h13 hm13 v4 ox0 hox0 u4 cx1 hcx1 v5 ox1 hox1 u5 cx2 hcx2
    l23 h23 hm23 w5 c23 hc23 w6 c24 hc24
    d1 dc1 hd1 d2 dc2 hd2 d3 dc3 hd3 d4 dc4 hd4 d5 dc5 hd5 d6 dc6 hd6 d7 dc7 hd7
    r0 s0h hs0 s1l s1h hs1 s2l s2h hs2 s3l s3h hs3
    r1 ac1 hac1 r2 ac2 hac2 r3 ac3 hac3 r4 ac4 hac4 r5 ac5 hac5 r6 ac6 hac6 r7 ac7 hac7
  let B : Nat := 2 ^ 64
  have hoff0 := sqr_off0_eq (B := B) a0.isLt a1.isLt a2.isLt a3.isLt hm1 hm2 hm3 ha01 ha02
    (by simpa [show (0#64 : BitVec 64).toNat = 0 from rfl] using ha03)
  have hoff1 := sqr_off1_eq (B := B) a1.isLt a2.isLt a3.isLt t3.isLt t4.isLt
    hm12 hm13 hcx0 hox0 hcx1
    (by simpa [show (0#64 : BitVec 64).toNat = 0 from rfl] using hox1)
    (by simpa [show (0#64 : BitVec 64).toNat = 0 from rfl] using hcx2)
  have hoff2 := sqr_off2_eq (B := B) a2.isLt a3.isLt u5.isLt hm23 hc23
    (by simpa [show (0#64 : BitVec 64).toNat = 0 from rfl] using hc24)
  have hdc6_le : dc6.toNat ≤ 1 := by cases dc6 <;> decide
  have hdbl := sqr_dbl_eq (B := B) (by decide) hdc6_le hd1 hd2 hd3 hd4 hd5 hd6
    (by simpa [show (0#64 : BitVec 64).toNat = 0 from rfl] using hd7)
  have hoff_tot :
      o1.toNat + B * (t2.toNat + B * (u3.toNat + B * (u4.toNat + B * (w5.toNat + B * w6.toNat)))) =
        a0.toNat * (a1.toNat + B * (a2.toNat + B * a3.toNat)) +
        B * B * (a1.toNat * (a2.toNat + B * a3.toNat)) +
        B * B * (B * B) * (a2.toNat * a3.toNat) := by
    grind
  have halg := sqr_diag_combine hoff_tot hdbl hs0 hs1 hs2 hs3 hac1 hac2 hac3 hac4 hac5 hac6 hac7
  have hA_lt : limbsVal [a0, a1, a2, a3] < 2 ^ 256 := limbsVal4_lt_pow256 a0 a1 a2 a3
  have hsq_lt : limbsVal [a0, a1, a2, a3] * limbsVal [a0, a1, a2, a3] <
      B * (B * (B * (B * (B * (B * (B * B)))))) := by
    have hpow8 : (2 : Nat) ^ 256 * 2 ^ 256 = B * (B * (B * (B * (B * (B * (B * B)))))) := by decide
    rw [← hpow8]
    exact Nat.mul_lt_mul_of_lt_of_le hA_lt (Nat.le_of_lt hA_lt) (by decide)
  refine hk r0 r1 r2 r3 r4 r5 r6 r7 ?_
  have halg' : ac7.toNat * (B * (B * (B * (B * (B * (B * (B * B))))))) +
      limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] =
      limbsVal [a0, a1, a2, a3] * limbsVal [a0, a1, a2, a3] := by
    simpa [limbsVal4_eq, limbsVal] using halg
  exact drop_high_carry halg' hsq_lt

theorem callReduce512K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hRed : ∀ args m Q X, feReduce5Spec args m Q X →
      Γ "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ z0 z1 z2 z3 : BitVec 64,
      limbsVal [z0, z1, z2, z3] = limbsVal [r0, r1, r2, r3, r4, r5, r6, r7] % p25519 →
      limbsVal [z0, z1, z2, z3] < p25519 →
      wp Γ Q X (k z0 z1 z2 z3) m) :
    wp Γ Q X (callReduce512K r0 r1 r2 r3 r4 r5 r6 r7 k) m := by
  unfold callReduce512K
  t_wp_unfold
  refine mulRowAccK_spec r4 r5 r6 r7 38#64 r0 r1 r2 r3 _ fun u0 u1 u2 u3 u4 hu => ?_
  have hu4_lt : u4.toNat < 2 ^ 32 := by
    have hsplit := limbsVal5_split u0 u1 u2 u3 u4
    have hH := limbsVal4_lt_pow256 r4 r5 r6 r7
    have hL := limbsVal4_lt_pow256 r0 r1 r2 r3
    have h38 : (38#64 : BitVec 64).toNat = 38 := rfl
    rw [h38] at hu
    have h39 : u4.toNat < 39 := by omega
    omega
  dsimp only [wp, vals, Arg.val]
  refine ⟨_, fun _ _ _ _ => False, hRed (u0, u1, u2, u3, u4, ()) m _ _
    ⟨hu4_lt, fun z0 z1 z2 z3 hzmod hzlt => hk z0 z1 z2 z3 ?_ hzlt⟩,
    fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩
  rw [hzmod, hu, show (38#64 : BitVec 64).toNat = 38 from rfl, limbsVal8_split,
    mod_p25519_fold256]
  congr 1; ac_rfl

theorem feSqr_correct (Γ : Env)
    (hRed : ∀ args m Q X, feReduce5Spec args m Q X →
      Γ "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, feSqrSpec args m Q X → Func.spec Γ feSqrProg args m Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.spec, Func.wp, feSqrProg]
  refine sqr4x4RegK_spec a0 a1 a2 a3 _ fun p0 p1 p2 p3 p4 p5 p6 p7 hp => ?_
  refine callReduce512K_spec hRed p0 p1 p2 p3 p4 p5 p6 p7 _ fun r0 r1 r2 r3 hrmod hrlt => ?_
  t_wp_unfold
  rw [hp] at hrmod
  exact hQ r0 r1 r2 r3 hrmod hrlt

private theorem callFeSqr_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqr : ∀ args m Q X, feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (a0 a1 a2 a3 : BitVec 64)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val Cont rs)
    (hk : ∀ y0 y1 y2 y3 : BitVec 64,
      limbsVal [y0, y1, y2, y3] = feSqr (limbsVal [a0, a1, a2, a3]) →
      limbsVal [y0, y1, y2, y3] < p25519 →
      wp Γ Q X (k (y0, y1, y2, y3, ())) m) :
    wp Γ Q X (.call "fe_sqr" (as := [i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, ()) k) m := by
  let P : Post [i64, i64, i64, i64] := fun (y0, y1, y2, y3, ()) m' =>
    m' = m ∧ limbsVal [y0, y1, y2, y3] = feSqr (limbsVal [a0, a1, a2, a3]) ∧
    limbsVal [y0, y1, y2, y3] < p25519
  exact ⟨P, fun _ _ _ _ => False,
    hSqr (a0, a1, a2, a3, ()) m P _ (fun y0 y1 y2 y3 h1 h2 => ⟨rfl, h1, h2⟩),
    fun ⟨y0, y1, y2, y3, ⟨⟩⟩ m' hP => hP.1 ▸ hk y0 y1 y2 y3 hP.2.1 hP.2.2,
    fun _ _ _ _ hx => nomatch hx⟩

theorem feSqrN_correct (Γ : Env)
    (hSqr : ∀ args m Q X, feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, feSqrNSpec args m Q X → Func.spec Γ feSqrNProg args m Q X := by
  rintro ⟨a0, a1, a2, a3, n, ⟨⟩⟩ m Q X ⟨hn1, hQ⟩
  dsimp only [Func.spec, Func.wp, feSqrNProg]
  let target := feSqrN (limbsVal [a0, a1, a2, a3]) n.toNat
  refine wp_loop_break_group
    (fun (r0, r1, r2, r3, ()) m' =>
      m' = m ∧ limbsVal [r0, r1, r2, r3] = target ∧ limbsVal [r0, r1, r2, r3] < p25519)
    (fun k (x0, x1, x2, x3, cnt, ()) m' =>
      m' = m ∧ 1 ≤ k ∧ k < 2 ^ 64 ∧ cnt = BitVec.ofNat 64 k ∧
      feSqrN (limbsVal [x0, x1, x2, x3]) k = target)
    ?_ ?_ ?_
  · intro _ ⟨r0, r1, r2, r3, ⟨⟩⟩ m' ⟨hm', hval, hlt⟩
    subst hm'
    dsimp only [Blocks.get_here]
    t_wp_unfold
    exact hQ r0 r1 r2 r3 hval hlt
  · intro B L k ⟨x0, x1, x2, x3, cnt, ⟨⟩⟩ m' hB hL ⟨hm', hk1, hk64, hcnt, hinv⟩
    subst hm' hcnt
    dsimp only [Blocks.get_here]
    refine callFeSqr_step hSqr x0 x1 x2 x3 _ fun y0 y1 y2 y3 hy hylt => ?_
    t_wp_unfold
    have hsub : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.succ_sub_one, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
    rw [hsub]
    have hinv' : feSqrN (limbsVal [y0, y1, y2, y3]) (k - 1) = target := by
      cases k with
      | zero => omega
      | succ k' =>
        rw [Nat.succ_sub_one, hy]
        simpa [feSqrN] using hinv
    refine ⟨fun hne => ?_, fun heq => ?_⟩
    · have hne0 : k - 1 ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
      exact hL (k - 1) (y0, y1, y2, y3, BitVec.ofNat 64 (k - 1), ()) m' (by omega)
        ⟨rfl, by omega, by omega, rfl, hinv'⟩
    · have hk0 : k - 1 = 0 := by
        have h := congrArg BitVec.toNat heq
        simpa [Nat.mod_eq_of_lt (by omega : k - 1 < 2 ^ 64)] using h
      rw [hk0, feSqrN, Nat.mod_eq_of_lt hylt] at hinv'
      exact hB (y0, y1, y2, y3, ()) m' ⟨rfl, hinv', hylt⟩
  · intro _ L _ hL
    t_wp_unfold
    refine hL n.toNat (a0, a1, a2, a3, n, ()) m ⟨rfl, hn1, n.isLt, ?_, rfl⟩
    exact (BitVec.eq_of_toNat_eq (by simp)).symm

theorem feMulPt_correct (Γ : Env)
    (hRed : ∀ args m Q X, feReduce5Spec args m Q X →
      Γ "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, feMulPtSpec args m Q X → Func.spec Γ feMulPtProg args m Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m Q X ⟨as, R, has, hm, hQ⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, feMulPtProg]
  refine load4K_spec a0 a1 a2 a3 hm ?_
  refine mul4x4RegK_spec a0 a1 a2 a3 b0 b1 b2 b3 _ fun p0 p1 p2 p3 p4 p5 p6 p7 hp => ?_
  refine callReduce512K_spec hRed p0 p1 p2 p3 p4 p5 p6 p7 _ fun r0 r1 r2 r3 hrmod hrlt => ?_
  t_wp_unfold
  rw [hp] at hrmod
  exact hQ r0 r1 r2 r3 hrmod hrlt

theorem feMulA24_correct (Γ : Env)
    (hRed : ∀ args m Q X, feReduce5Spec args m Q X →
      Γ "fe_reduce5" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, feMulA24Spec args m Q X → Func.spec Γ feMulA24Prog args m Q X := by
  rintro ⟨a0, a1, a2, a3, ⟨⟩⟩ m Q X hQ
  dsimp only [Func.spec, Func.wp, feMulA24Prog]
  t_wp_unfold
  refine mulRow0K_spec a0 a1 a2 a3 121665#64 _ fun u0 u1 u2 u3 u4 hu => ?_
  have hu4_lt : u4.toNat < 2 ^ 32 := by
    have hsplit := limbsVal5_split u0 u1 u2 u3 u4
    have hA := limbsVal4_lt_pow256 a0 a1 a2 a3
    have hc : (121665#64 : BitVec 64).toNat = 121665 := rfl
    rw [hc] at hu
    have : u4.toNat < 121665 := by omega
    omega
  dsimp only [wp, vals, Arg.val]
  refine ⟨_, fun _ _ _ _ => False, hRed (u0, u1, u2, u3, u4, ()) m _ _
    ⟨hu4_lt, fun r0 r1 r2 r3 hrmod hrlt => ?_⟩,
    fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩
  rw [hu] at hrmod
  exact hQ r0 r1 r2 r3 hrmod hrlt

theorem feAddPt_correct (Γ : Env) :
    ∀ args m Q X, feAddPtSpec args m Q X → Func.spec Γ feAddPtProg args m Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m Q X ⟨as, R, has, hAlt, hBlt, hm, hQ⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, feAddPtProg]
  refine load4K_spec a0 a1 a2 a3 hm ?_
  refine add4K_spec a0 a1 a2 a3 b0 b1 b2 b3 _ fun s0 s1 s2 s3 c3 hsum => ?_
  refine condSubPK_spec s0 s1 s2 s3 _ fun r0 r1 r2 r3 hr => ?_
  t_wp_unfold
  have hS_eq : limbsVal [s0, s1, s2, s3] =
      limbsVal [a0, a1, a2, a3] + limbsVal [b0, b1, b2, b3] :=
    drop_high_carry hsum (by have := two_p25519_lt; omega)
  have hS_lt : limbsVal [s0, s1, s2, s3] < 2 * p25519 := by omega
  have ⟨hmod, hlt⟩ := condSub_lt2p_eq_mod hS_lt
  rw [← hr, hS_eq] at hmod
  rw [← hr] at hlt
  exact hQ r0 r1 r2 r3 hmod hlt

theorem feSubPt_correct (Γ : Env) :
    ∀ args m Q X, feSubPtSpec args m Q X → Func.spec Γ feSubPtProg args m Q X := by
  rintro ⟨pa, b0, b1, b2, b3, ⟨⟩⟩ m Q X ⟨as, R, has, hAlt, hBlt, hm, hQ⟩
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4_bv_eq has
  dsimp only [Func.spec, Func.wp, feSubPtProg]
  refine load4K_spec a0 a1 a2 a3 hm ?_
  refine sub4K_spec a0 a1 a2 a3 b0 b1 b2 b3 _ fun d0 d1 d2 d3 w3 hsub => ?_
  refine addImm4K_spec d0 d1 d2 d3 p0 p1 p2 p3 _ fun s0 s1 s2 s3 c3 hadd => ?_
  rw [limbsVal_p25519] at hadd
  refine select4K_spec w3 s0 s1 s2 s3 d0 d1 d2 d3 _ ?_
  have hd_lt := limbsVal4_lt_pow256 d0 d1 d2 d3
  have hs_lt := limbsVal4_lt_pow256 s0 s1 s2 s3
  have hp_lt : p25519 < 2 ^ 256 := by have := two_p25519_lt; omega
  generalize limbsVal [a0, a1, a2, a3] = A at hAlt hsub hQ
  generalize limbsVal [b0, b1, b2, b3] = B at hBlt hsub hQ
  cases w3
  · t_wp_unfold
    refine hQ d0 d1 d2 d3 ?_ ?_
    · generalize limbsVal [d0, d1, d2, d3] = D at hd_lt hsub ⊢
      generalize (2 : Nat) ^ 256 = M at hd_lt hp_lt hsub
      change D + B = A + 0 * M at hsub
      have hle : B ≤ A := by omega
      unfold feSub; simp only [hle, ↓reduceIte]; omega
    · generalize limbsVal [d0, d1, d2, d3] = D at hd_lt hsub ⊢
      generalize (2 : Nat) ^ 256 = M at hd_lt hp_lt hsub
      change D + B = A + 0 * M at hsub; omega
  · t_wp_unfold
    refine hQ s0 s1 s2 s3 ?_ ?_
    · generalize limbsVal [d0, d1, d2, d3] = D at hd_lt hsub hadd
      generalize limbsVal [s0, s1, s2, s3] = S at hs_lt hadd ⊢
      generalize (2 : Nat) ^ 256 = M at hd_lt hs_lt hp_lt hsub hadd
      change D + B = A + 1 * M at hsub
      have hgt : ¬ B ≤ A := by omega
      have hc3 : c3 = true := by
        cases c3
        · change 0 * M + S = D + p25519 at hadd; omega
        · rfl
      subst hc3
      change 1 * M + S = D + p25519 at hadd
      unfold feSub; simp only [hgt, ↓reduceIte]; omega
    · generalize limbsVal [d0, d1, d2, d3] = D at hd_lt hsub hadd
      generalize limbsVal [s0, s1, s2, s3] = S at hs_lt hadd ⊢
      generalize (2 : Nat) ^ 256 = M at hd_lt hs_lt hp_lt hsub hadd
      change D + B = A + 1 * M at hsub
      have hc3 : c3 = true := by
        cases c3
        · change 0 * M + S = D + p25519 at hadd; omega
        · rfl
      subst hc3
      change 1 * M + S = D + p25519 at hadd; omega

private theorem cswap_mask_0 (a b : BitVec 64) :
    a ^^^ ((a ^^^ b) &&& ((0 : BitVec 64) - 0#64)) = a ∧
    b ^^^ ((a ^^^ b) &&& ((0 : BitVec 64) - 0#64)) = b := by
  have h0 : ((0 : BitVec 64) - 0#64) = 0#64 := rfl
  rw [h0, BitVec.and_zero, BitVec.xor_zero, BitVec.xor_zero]
  exact ⟨rfl, rfl⟩

private theorem cswap_mask_1 (a b : BitVec 64) :
    a ^^^ ((a ^^^ b) &&& ((0 : BitVec 64) - 1#64)) = b ∧
    b ^^^ ((a ^^^ b) &&& ((0 : BitVec 64) - 1#64)) = a := by
  have h1 : ((0 : BitVec 64) - 1#64) = BitVec.allOnes 64 := by decide
  rw [h1, BitVec.and_allOnes]
  constructor
  · ext i hi; simp only [BitVec.getElem_xor]; cases a[i] <;> cases b[i] <;> rfl
  · ext i hi; simp only [BitVec.getElem_xor]; cases a[i] <;> cases b[i] <;> rfl

theorem feCswap2_correct (Γ : Env) :
    ∀ args m Q X, feCswap2Spec args m Q X → Func.spec Γ feCswap2Prog args m Q X := by
  rintro ⟨swapBit, a0, a1, b0, b1, ⟨⟩⟩ m Q X ⟨hlt2, hQ⟩
  dsimp only [Func.spec, Func.wp, feCswap2Prog]
  t_wp_unfold
  have hcases : swapBit = 0#64 ∨ swapBit = 1#64 := by
    by_cases h0 : swapBit.toNat = 0
    · exact Or.inl (BitVec.eq_of_toNat_eq h0)
    · exact Or.inr (BitVec.eq_of_toNat_eq (show swapBit.toNat = (1#64).toNat by
        change swapBit.toNat = 1; omega))
  rcases hcases with rfl | rfl
  · simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_ne_one, ↓reduceIte] at hQ
    rw [(cswap_mask_0 a0 b0).1, (cswap_mask_0 a0 b0).2,
        (cswap_mask_0 a1 b1).1, (cswap_mask_0 a1 b1).2]
    exact hQ
  · simp only [show (1#64 : BitVec 64).toNat = 1 from rfl, ↓reduceIte] at hQ
    rw [(cswap_mask_1 a0 b0).1, (cswap_mask_1 a0 b0).2,
        (cswap_mask_1 a1 b1).1, (cswap_mask_1 a1 b1).2]
    exact hQ

/-! ## 4. Helper Call Combinator Specs (`callFeMulK`, `callFeAddK`, `callFeSubK`, `callCswap4K`) -/

theorem callFeMulK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hMul : ∀ args m Q X, feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) m',
      limbsVal [r0, r1, r2, r3] =
        feMul (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wp Γ Q X (k r0 r1 r2 r3) m') :
    wp Γ Q X (callFeMulK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold callFeMulK callFeBinPtK
  refine store4K_spec htmp hm fun m' hm' => ?_
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, fun _ _ _ _ => False, hMul (tmp, b0, b1, b2, b3, ()) m' _ _
    ⟨[a0, a1, a2, a3], R, rfl, hm', fun r0 r1 r2 r3 hval hlt =>
      hk r0 r1 r2 r3 m' hval hlt hm'⟩,
    fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩

theorem callFeAddK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hAdd : ∀ args m Q X, feAddPtSpec args m Q X →
      Γ "fe_add_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (ha : limbsVal [a0, a1, a2, a3] < p25519) (hb : limbsVal [b0, b1, b2, b3] < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) m',
      limbsVal [r0, r1, r2, r3] =
        feAdd (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wp Γ Q X (k r0 r1 r2 r3) m') :
    wp Γ Q X (callFeAddK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold callFeAddK callFeBinPtK
  refine store4K_spec htmp hm fun m' hm' => ?_
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, fun _ _ _ _ => False, hAdd (tmp, b0, b1, b2, b3, ()) m' _ _
    ⟨[a0, a1, a2, a3], R, rfl, ha, hb, hm', fun r0 r1 r2 r3 hval hlt =>
      hk r0 r1 r2 r3 m' hval hlt hm'⟩,
    fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩

theorem callFeSubK_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSub : ∀ args m Q X, feSubPtSpec args m Q X →
      Γ "fe_sub_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp : tmp0.length = 4) (hm : (array64 tmp tmp0 ⋆ R) m)
    (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (ha : limbsVal [a0, a1, a2, a3] < p25519) (hb : limbsVal [b0, b1, b2, b3] < p25519)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ (r0 r1 r2 r3 : BitVec 64) m',
      limbsVal [r0, r1, r2, r3] =
        feSub (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      limbsVal [r0, r1, r2, r3] < p25519 →
      (array64 tmp [a0, a1, a2, a3] ⋆ R) m' →
      wp Γ Q X (k r0 r1 r2 r3) m') :
    wp Γ Q X (callFeSubK tmp a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold callFeSubK callFeBinPtK
  refine store4K_spec htmp hm fun m' hm' => ?_
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, fun _ _ _ _ => False, hSub (tmp, b0, b1, b2, b3, ()) m' _ _
    ⟨[a0, a1, a2, a3], R, rfl, ha, hb, hm', fun r0 r1 r2 r3 hval hlt =>
      hk r0 r1 r2 r3 m' hval hlt hm'⟩,
    fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩

theorem callCswap4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hCsw : ∀ args m Q X, feCswap2Spec args m Q X →
      Γ "fe_cswap2" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (swapBit a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (hsw : swapBit.toNat < 2)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ na0 na1 na2 na3 nb0 nb1 nb2 nb3 : BitVec 64,
      (limbsVal [na0, na1, na2, na3], limbsVal [nb0, nb1, nb2, nb3]) =
        cswapNat swapBit.toNat (limbsVal [a0, a1, a2, a3]) (limbsVal [b0, b1, b2, b3]) →
      (limbsVal [a0, a1, a2, a3] < p25519 → limbsVal [b0, b1, b2, b3] < p25519 →
        limbsVal [na0, na1, na2, na3] < p25519 ∧ limbsVal [nb0, nb1, nb2, nb3] < p25519) →
      wp Γ Q X (k na0 na1 na2 na3 nb0 nb1 nb2 nb3) m) :
    wp Γ Q X (callCswap4K swapBit a0 a1 a2 a3 b0 b1 b2 b3 k) m := by
  unfold callCswap4K
  dsimp only [wp, vals, Arg.val]
  by_cases h1 : swapBit.toNat = 1
  · refine ⟨_, fun _ _ _ _ => False, hCsw (swapBit, a0, a1, b0, b1, ()) m _ _ ⟨hsw, ?_⟩,
      fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩
    simp only [h1, ↓reduceIte]
    refine ⟨_, fun _ _ _ _ => False, hCsw (swapBit, a2, a3, b2, b3, ()) m _ _ ⟨hsw, ?_⟩,
      fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩
    simp only [h1, ↓reduceIte]
    exact hk b0 b1 b2 b3 a0 a1 a2 a3 (by simp [cswapNat, h1]) (fun ha hb => ⟨hb, ha⟩)
  · have h0 : swapBit.toNat = 0 := by omega
    refine ⟨_, fun _ _ _ _ => False, hCsw (swapBit, a0, a1, b0, b1, ()) m _ _ ⟨hsw, ?_⟩,
      fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩
    simp only [h1, ↓reduceIte]
    refine ⟨_, fun _ _ _ _ => False, hCsw (swapBit, a2, a3, b2, b3, ()) m _ _ ⟨hsw, ?_⟩,
      fun _ _ hp => hp, fun _ _ _ _ hx => nomatch hx⟩
    simp only [h1, ↓reduceIte]
    exact hk a0 a1 a2 a3 b0 b1 b2 b3 (by simp [cswapNat, h0]) (fun ha hb => ⟨ha, hb⟩)

/-! ## 5. Correctness of `fe_inv` and Limb-Level Clamping / Decoding / Bit-Extraction -/

private theorem callFeSqrN_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hSqrN : ∀ args m Q X, feSqrNSpec args m Q X →
      Γ "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (a0 a1 a2 a3 : BitVec 64) (n : BitVec 64) (hn : 1 ≤ n.toNat)
    (k : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × Unit) → Expr Val Cont rs)
    (hk : ∀ y0 y1 y2 y3 : BitVec 64,
      limbsVal [y0, y1, y2, y3] = feSqrN (limbsVal [a0, a1, a2, a3]) n.toNat →
      limbsVal [y0, y1, y2, y3] < p25519 →
      wp Γ Q X (k (y0, y1, y2, y3, ())) m) :
    wp Γ Q X (.call "fe_sqr_n" (as := [i64, i64, i64, i64, i64]) (bs := [i64, i64, i64, i64])
      (Arg.var a0, Arg.var a1, Arg.var a2, Arg.var a3, Arg.imm n, ()) k) m := by
  let P : Post [i64, i64, i64, i64] := fun (y0, y1, y2, y3, ()) m' =>
    m' = m ∧ limbsVal [y0, y1, y2, y3] = feSqrN (limbsVal [a0, a1, a2, a3]) n.toNat ∧
    limbsVal [y0, y1, y2, y3] < p25519
  exact ⟨P, fun _ _ _ _ => False,
    hSqrN (a0, a1, a2, a3, n, ()) m P _ ⟨hn, fun y0 y1 y2 y3 h1 h2 => ⟨rfl, h1, h2⟩⟩,
    fun ⟨y0, y1, y2, y3, ⟨⟩⟩ m' hP => hP.1 ▸ hk y0 y1 y2 y3 hP.2.1 hP.2.2,
    fun _ _ _ _ hx => nomatch hx⟩

theorem feInv_correct (Γ : Env)
    (hSqr : ∀ args m Q X, feSqrSpec args m Q X →
      Γ "fe_sqr" [i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hSqrN : ∀ args m Q X, feSqrNSpec args m Q X →
      Γ "fe_sqr_n" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X)
    (hMul : ∀ args m Q X, feMulPtSpec args m Q X →
      Γ "fe_mul_pt" [i64, i64, i64, i64, i64] [i64, i64, i64, i64] args m Q X) :
    ∀ args m Q X, feInvSpec args m Q X → Func.spec Γ feInvProg args m Q X := by
  rintro ⟨tmp, z0, z1, z2, z3, ⟨⟩⟩ m Q X ⟨tmp0, R, htmp0, hm0, hQ⟩
  dsimp only [Func.spec, Func.wp, feInvProg]
  refine callFeSqr_step hSqr z0 z1 z2 z3 _ fun v1_0 v1_1 v1_2 v1_3 hv1 _ => ?_
  refine callFeSqrN_step hSqrN v1_0 v1_1 v1_2 v1_3 2#64 (by decide) _
    fun v2_0 v2_1 v2_2 v2_3 hv2 _ => ?_
  refine callFeMulK_spec hMul htmp0 hm0 v2_0 v2_1 v2_2 v2_3 z0 z1 z2 z3 _
    fun v3_0 v3_1 v3_2 v3_3 m3 hv3 _ hm3 => ?_
  refine callFeMulK_spec hMul rfl hm3 v1_0 v1_1 v1_2 v1_3 v3_0 v3_1 v3_2 v3_3 _
    fun v4_0 v4_1 v4_2 v4_3 m4 hv4 _ hm4 => ?_
  refine callFeSqr_step hSqr v4_0 v4_1 v4_2 v4_3 _ fun v5_0 v5_1 v5_2 v5_3 hv5 _ => ?_
  refine callFeMulK_spec hMul rfl hm4 v3_0 v3_1 v3_2 v3_3 v5_0 v5_1 v5_2 v5_3 _
    fun v6_0 v6_1 v6_2 v6_3 m6 hv6 _ hm6 => ?_
  refine callFeSqrN_step hSqrN v6_0 v6_1 v6_2 v6_3 5#64 (by decide) _
    fun v7_0 v7_1 v7_2 v7_3 hv7 _ => ?_
  refine callFeMulK_spec hMul rfl hm6 v7_0 v7_1 v7_2 v7_3 v6_0 v6_1 v6_2 v6_3 _
    fun v8_0 v8_1 v8_2 v8_3 m8 hv8 _ hm8 => ?_
  refine callFeSqrN_step hSqrN v8_0 v8_1 v8_2 v8_3 10#64 (by decide) _
    fun v9_0 v9_1 v9_2 v9_3 hv9 _ => ?_
  refine callFeMulK_spec hMul rfl hm8 v9_0 v9_1 v9_2 v9_3 v8_0 v8_1 v8_2 v8_3 _
    fun v10_0 v10_1 v10_2 v10_3 m10 hv10 _ hm10 => ?_
  refine callFeSqrN_step hSqrN v10_0 v10_1 v10_2 v10_3 20#64 (by decide) _
    fun v11_0 v11_1 v11_2 v11_3 hv11 _ => ?_
  refine callFeMulK_spec hMul rfl hm10 v11_0 v11_1 v11_2 v11_3 v10_0 v10_1 v10_2 v10_3 _
    fun v12_0 v12_1 v12_2 v12_3 m12 hv12 _ hm12 => ?_
  refine callFeSqrN_step hSqrN v12_0 v12_1 v12_2 v12_3 10#64 (by decide) _
    fun v13_0 v13_1 v13_2 v13_3 hv13 _ => ?_
  refine callFeMulK_spec hMul rfl hm12 v13_0 v13_1 v13_2 v13_3 v8_0 v8_1 v8_2 v8_3 _
    fun v14_0 v14_1 v14_2 v14_3 m14 hv14 _ hm14 => ?_
  refine callFeSqrN_step hSqrN v14_0 v14_1 v14_2 v14_3 50#64 (by decide) _
    fun v15_0 v15_1 v15_2 v15_3 hv15 _ => ?_
  refine callFeMulK_spec hMul rfl hm14 v15_0 v15_1 v15_2 v15_3 v14_0 v14_1 v14_2 v14_3 _
    fun v16_0 v16_1 v16_2 v16_3 m16 hv16 _ hm16 => ?_
  refine callFeSqrN_step hSqrN v16_0 v16_1 v16_2 v16_3 100#64 (by decide) _
    fun v17_0 v17_1 v17_2 v17_3 hv17 _ => ?_
  refine callFeMulK_spec hMul rfl hm16 v17_0 v17_1 v17_2 v17_3 v16_0 v16_1 v16_2 v16_3 _
    fun v18_0 v18_1 v18_2 v18_3 m18 hv18 _ hm18 => ?_
  refine callFeSqrN_step hSqrN v18_0 v18_1 v18_2 v18_3 50#64 (by decide) _
    fun v19_0 v19_1 v19_2 v19_3 hv19 _ => ?_
  refine callFeMulK_spec hMul rfl hm18 v19_0 v19_1 v19_2 v19_3 v14_0 v14_1 v14_2 v14_3 _
    fun v20_0 v20_1 v20_2 v20_3 m20 hv20 _ hm20 => ?_
  refine callFeSqrN_step hSqrN v20_0 v20_1 v20_2 v20_3 5#64 (by decide) _
    fun v21_0 v21_1 v21_2 v21_3 hv21 _ => ?_
  refine callFeMulK_spec hMul rfl hm20 v21_0 v21_1 v21_2 v21_3 v4_0 v4_1 v4_2 v4_3 _
    fun r0 r1 r2 r3 mF hr hrlt hmF => ?_
  t_wp_unfold
  refine hQ r0 r1 r2 r3 [v21_0, v21_1, v21_2, v21_3] mF rfl ?_ hrlt hmF
  change _ = feInvChain (limbsVal [z0, z1, z2, z3])
  unfold feInvChain
  dsimp only []
  rw [hr, hv21, hv20, hv19, hv18, hv17, hv16, hv15, hv14, hv13, hv12, hv11,
      hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1]
  rfl

private theorem mask_not7_lo :
    ∀ j : Fin 64, j.val < 3 → (0xfffffffffffffff8#64 : BitVec 64)[j.val] = false := by
  decide

private theorem mask_not7_bit :
    ∀ j : Fin 64, 3 ≤ j.val → (0xfffffffffffffff8#64 : BitVec 64)[j.val] = true := by
  decide

private theorem bv64_and_not7_eq_shift (s0 : BitVec 64) :
    s0 &&& (0xfffffffffffffff8 : BitVec 64) = (s0 >>> 3) <<< 3 := by
  change s0 &&& 0xfffffffffffffff8#64 = (s0 >>> 3) <<< 3
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  by_cases h3 : i < 3
  · have hm : (0xfffffffffffffff8#64 : BitVec 64)[i] = false := mask_not7_lo ⟨i, hi⟩ h3
    simp [h3, hm]
  · have hm : (0xfffffffffffffff8#64 : BitVec 64)[i] = true :=
      mask_not7_bit ⟨i, hi⟩ (show 3 ≤ i by omega)
    have hadd : 3 + (i - 3) = i := by omega
    simp [h3, hm, hadd, BitVec.getLsbD_eq_getElem hi]

private theorem bv64_and_not7_toNat (s0 : BitVec 64) :
    (s0 &&& (0xfffffffffffffff8 : BitVec 64)).toNat = (s0.toNat / 8) * 8 := by
  rw [bv64_and_not7_eq_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlt := s0.isLt
  change ((s0.toNat / 8) * 8) % 2 ^ 64 = (s0.toNat / 8) * 8
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_and_mask62_or_bit62_toNat (s3 : BitVec 64) :
    ((s3 &&& (0x3fffffffffffffff : BitVec 64)) ||| (0x4000000000000000 : BitVec 64)).toNat =
      s3.toNat % 2 ^ 62 + 2 ^ 62 := by
  change ((s3 &&& 0x3fffffffffffffff#64) ||| 0x4000000000000000#64).toNat = _
  let t3 := s3 &&& 0x3fffffffffffffff#64
  have hdisj : t3 &&& 0x4000000000000000#64 = 0#64 := by
    dsimp only [t3]
    rw [BitVec.and_assoc]
    have hz : (0x3fffffffffffffff#64 : BitVec 64) &&& 0x4000000000000000#64 = 0#64 := by decide
    rw [hz, BitVec.and_zero]
  have hor : (t3 ||| 0x4000000000000000#64) = t3 + 0x4000000000000000#64 :=
    (BitVec.add_eq_or_of_and_eq_zero t3 0x4000000000000000#64 hdisj).symm
  have ht3 : t3.toNat = s3.toNat % 2 ^ 62 := by
    dsimp only [t3]
    rw [BitVec.toNat_and, show (0x3fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 62 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod s3.toNat 62
  rw [hor, BitVec.toNat_add, ht3,
    show (0x4000000000000000#64 : BitVec 64).toNat = 2 ^ 62 by decide]
  have hlt : s3.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

theorem clampScalar4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (s0 s1 s2 s3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ k0 k1 k2 k3 : BitVec 64,
      limbsVal [k0, k1, k2, k3] = clampScalarNat (limbsVal [s0, s1, s2, s3]) →
      wp Γ Q X (k k0 k1 k2 k3) m) :
    wp Γ Q X (clampScalar4K s0 s1 s2 s3 k) m := by
  unfold clampScalar4K
  t_wp_unfold
  refine hk _ _ _ _ ?_
  unfold clampScalarNat
  rw [limbsVal4_eq, limbsVal4_eq, bv64_and_not7_toNat, bv64_and_mask62_or_bit62_toNat]
  let low := s0.toNat + 2 ^ 64 * (s1.toNat + 2 ^ 64 * s2.toNat)
  have hlow_lt : low < 2 ^ 192 := by
    dsimp only [low]
    have h0 := s0.isLt; have h1 := s1.isLt; have h2 := s2.isLt
    have hp1 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have hp2 : (2 : Nat) ^ 64 * 2 ^ 128 = 2 ^ 192 := by decide
    omega
  have hrhs_shape : s0.toNat + 2 ^ 64 * (s1.toNat + 2 ^ 64 * (s2.toNat + 2 ^ 64 * s3.toNat)) =
      low + 2 ^ 192 * s3.toNat := by
    dsimp only [low]
    have : (2 : Nat) ^ 64 * (2 ^ 64 * 2 ^ 64) = 2 ^ 192 := by decide
    grind
  rw [hrhs_shape]
  have hs3_split : s3.toNat = 2 ^ 62 * (s3.toNat / 2 ^ 62) + s3.toNat % 2 ^ 62 := by omega
  have h254 : (2 : Nat) ^ 192 * 2 ^ 62 = 2 ^ 254 := by decide
  have hmod254 : (low + 2 ^ 192 * s3.toNat) % 2 ^ 254 = low + 2 ^ 192 * (s3.toNat % 2 ^ 62) := by
    have hrw : low + 2 ^ 192 * s3.toNat =
        (low + 2 ^ 192 * (s3.toNat % 2 ^ 62)) + 2 ^ 254 * (s3.toNat / 2 ^ 62) := by
      conv => lhs; rw [hs3_split]
      rw [Nat.mul_add, ← Nat.mul_assoc, h254]; ac_rfl
    have hrem : s3.toNat % 2 ^ 62 ≤ 2 ^ 62 - 1 := by
      have := Nat.mod_lt s3.toNat (by decide : 0 < 2 ^ 62); omega
    have hmul : 2 ^ 192 * (s3.toNat % 2 ^ 62) ≤ 2 ^ 192 * (2 ^ 62 - 1) :=
      Nat.mul_le_mul_left _ hrem
    have hstep : 2 ^ 192 + 2 ^ 192 * (2 ^ 62 - 1) = 2 ^ 254 := by decide
    rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod254]
  dsimp only [low]
  have h8_64 : (2 : Nat) ^ 64 = 8 * 2 ^ 61 := by decide
  have hdiv :
      (s0.toNat + 2 ^ 64 * (s1.toNat + 2 ^ 64 * s2.toNat) +
        2 ^ 192 * (s3.toNat % 2 ^ 62)) / 8 =
      s0.toNat / 8 + 2 ^ 61 * (s1.toNat + 2 ^ 64 * s2.toNat) +
        2 ^ 189 * (s3.toNat % 2 ^ 62) := by
    have h192 : (2 : Nat) ^ 192 = 8 * 2 ^ 189 := by decide
    have hrw : s0.toNat + 2 ^ 64 * (s1.toNat + 2 ^ 64 * s2.toNat) +
        2 ^ 192 * (s3.toNat % 2 ^ 62) =
        s0.toNat + 8 * (2 ^ 61 * (s1.toNat + 2 ^ 64 * s2.toNat) +
          2 ^ 189 * (s3.toNat % 2 ^ 62)) := by
      rw [h192]; conv => lhs; arg 1; arg 2; rw [h8_64]
      grind
    rw [hrw, Nat.add_mul_div_left _ _ (by decide)]; ac_rfl
  rw [hdiv]
  have hpow192 : (2 : Nat) ^ 64 * (2 ^ 64 * 2 ^ 64) = 2 ^ 192 := by decide
  have hpow189 : (2 : Nat) ^ 189 * 8 = 2 ^ 192 := by decide
  have hpow61 : (2 : Nat) ^ 61 * 8 = 2 ^ 64 := by decide
  grind

theorem decodeU4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (u0 u1 u2 u3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont rs)
    (hk : ∀ x0 x1 x2 x3 : BitVec 64,
      limbsVal [x0, x1, x2, x3] = decodeUNat (limbsVal [u0, u1, u2, u3]) →
      limbsVal [x0, x1, x2, x3] < p25519 →
      wp Γ Q X (k x0 x1 x2 x3) m) :
    wp Γ Q X (decodeU4K u0 u1 u2 u3 k) m := by
  unfold decodeU4K
  t_wp_unfold
  refine condSubPK_spec u0 u1 u2 (u3 &&& 0x7fffffffffffffff#64) _ fun x0 x1 x2 x3 hx => ?_
  have hu3m : (u3 &&& 0x7fffffffffffffff#64).toNat = u3.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 by decide]
    exact Nat.and_two_pow_sub_one_eq_mod u3.toNat 63
  have hm_lt : limbsVal [u0, u1, u2, u3 &&& 0x7fffffffffffffff#64] < 2 ^ 255 := by
    rw [limbsVal4_eq, hu3m]
    have h0 := u0.isLt; have h1 := u1.isLt; have h2 := u2.isLt
    have h3 : u3.toNat % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by decide)
    have hp1 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have hp2 : (2 : Nat) ^ 64 * 2 ^ 128 = 2 ^ 192 := by decide
    have hp3 : (2 : Nat) ^ 64 * 2 ^ 192 = 2 ^ 256 := by decide
    have hp4 : (2 : Nat) ^ 192 * 2 ^ 63 = 2 ^ 255 := by decide
    grind
  have hm_eq : limbsVal [u0, u1, u2, u3 &&& 0x7fffffffffffffff#64] =
      limbsVal [u0, u1, u2, u3] % 2 ^ 255 := by
    have hu3_split : u3.toNat = 2 ^ 63 * (u3.toNat / 2 ^ 63) + u3.toNat % 2 ^ 63 := by omega
    have hrw : limbsVal [u0, u1, u2, u3] =
        limbsVal [u0, u1, u2, u3 &&& 0x7fffffffffffffff#64] +
          2 ^ 255 * (u3.toNat / 2 ^ 63) := by
      rw [limbsVal4_eq, limbsVal4_eq, hu3m]
      conv => lhs; rw [hu3_split]
      have hp : (2 : Nat) ^ 64 * (2 ^ 64 * (2 ^ 64 * 2 ^ 63)) = 2 ^ 255 := by decide
      grind
    rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm_lt]
  have h2p : limbsVal [u0, u1, u2, u3 &&& 0x7fffffffffffffff#64] < 2 * p25519 :=
    Nat.lt_trans hm_lt (by decide : 2 ^ 255 < 2 * p25519)
  have ⟨hmod, hlt⟩ := condSub_lt2p_eq_mod h2p
  rw [← hx] at hmod hlt
  rw [hm_eq] at hmod
  exact hk x0 x1 x2 x3 hmod hlt

theorem extractBit4K_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (k0 k1 k2 k3 bitIdx : BitVec 64) (hidx : bitIdx.toNat < 256)
    (k : BitVec 64 → Expr Val Cont rs)
    (hk : ∀ kt : BitVec 64,
      kt.toNat = (limbsVal [k0, k1, k2, k3] / 2 ^ bitIdx.toNat) % 2 ∧ kt.toNat < 2 →
      wp Γ Q X (k kt) m) :
    wp Γ Q X (extractBit4K k0 k1 k2 k3 bitIdx k) m := by
  unfold extractBit4K
  t_wp_unfold
  refine hk _ ?_
  let q := bitIdx.toNat / 64
  let r := bitIdx.toNat % 64
  have hr_lt : r < 64 := Nat.mod_lt _ (by decide)
  have hq_lt : q < 4 := by dsimp only [q]; omega
  have hsplit : bitIdx.toNat = 64 * q + r := by dsimp only [q, r]; omega
  have hwidx : (bitIdx >>> 6).toNat = q := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hsh : (bitIdx &&& (63 : BitVec 64)).toNat % 64 = r := by
    change (bitIdx &&& 63#64).toNat % 64 = r
    rw [BitVec.toNat_and, show (63#64 : BitVec 64).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod bitIdx.toNat 6]
    exact Nat.mod_eq_of_lt hr_lt
  have hand1 : ∀ w : BitVec 64,
      ((w >>> ((bitIdx &&& (63 : BitVec 64)).toNat % 64)) &&& (1 : BitVec 64)).toNat =
        (w.toNat / 2 ^ r) % 2 ∧
      ((w >>> ((bitIdx &&& (63 : BitVec 64)).toNat % 64)) &&& (1 : BitVec 64)).toNat < 2 := by
    intro w
    have h1 : ((w >>> ((bitIdx &&& (63 : BitVec 64)).toNat % 64)) &&& (1 : BitVec 64)).toNat =
        (w.toNat / 2 ^ r) % 2 := by
      rw [hsh]
      change ((w >>> r) &&& 1#64).toNat = _
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    exact ⟨h1, h1 ▸ Nat.mod_lt _ (by decide)⟩
  have heq_iff : ∀ (c : Nat) (cbv : BitVec 64), c < 4 → cbv.toNat = c →
      (bitIdx >>> 6 = cbv ↔ q = c) := by
    intro c cbv _ hcbv
    constructor
    · intro h; have := congrArg BitVec.toNat h; omega
    · intro h; apply BitVec.eq_of_toNat_eq; omega
  have h0eq : (bitIdx >>> 6 = (0 : BitVec 64)) ↔ q = 0 := heq_iff 0 0 (by decide) rfl
  have h1eq : (bitIdx >>> 6 = (1 : BitVec 64)) ↔ q = 1 := heq_iff 1 1 (by decide) rfl
  have h2eq : (bitIdx >>> 6 = (2 : BitVec 64)) ↔ q = 2 := heq_iff 2 2 (by decide) rfl
  have hdiv64 : ∀ (lo hi : Nat), lo < 2 ^ 64 → (lo + 2 ^ 64 * hi) / 2 ^ 64 = hi := by
    intro lo hi hlo
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
  have hdiv_mod2 : ∀ (lo hi : Nat), lo < 2 ^ 64 →
      ((lo + 2 ^ 64 * hi) / 2 ^ r) % 2 = (lo / 2 ^ r) % 2 := by
    intro lo hi _
    have hpow : 2 ^ 64 = 2 ^ r * (2 * 2 ^ (63 - r)) := by
      rw [show 2 * 2 ^ (63 - r) = 2 ^ (64 - r) by
        rw [show 64 - r = (63 - r) + 1 by omega, Nat.pow_succ, Nat.mul_comm], ← Nat.pow_add]
      congr 1; omega
    have hrw : lo + 2 ^ 64 * hi = lo + 2 ^ r * (2 * (2 ^ (63 - r) * hi)) := by
      rw [hpow]; ac_rfl
    rw [hrw, Nat.add_mul_div_left _ _ (Nat.two_pow_pos r), Nat.add_mul_mod_self_left]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with hq | hq | hq | hq
  · rw [ite_eq_left (h0eq.mpr hq)]
    have ⟨h1, h2⟩ := hand1 k0
    refine ⟨h1.trans ?_, h2⟩
    rw [hsplit, hq, Nat.mul_zero, Nat.zero_add, limbsVal4_eq,
      hdiv_mod2 k0.toNat _ k0.isLt]
  · have hn0 : ¬ (bitIdx >>> 6 = (0 : BitVec 64)) := fun h => by have := h0eq.mp h; omega
    rw [ite_eq_right hn0, ite_eq_left (h1eq.mpr hq)]
    have ⟨h1, h2⟩ := hand1 k1
    refine ⟨h1.trans ?_, h2⟩
    rw [hsplit, hq, Nat.mul_one, Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq,
      hdiv64 k0.toNat _ k0.isLt, hdiv_mod2 k1.toNat _ k1.isLt]
  · have hn0 : ¬ (bitIdx >>> 6 = (0 : BitVec 64)) := fun h => by have := h0eq.mp h; omega
    have hn1 : ¬ (bitIdx >>> 6 = (1 : BitVec 64)) := fun h => by have := h1eq.mp h; omega
    rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_left (h2eq.mpr hq)]
    have ⟨h1, h2⟩ := hand1 k2
    refine ⟨h1.trans ?_, h2⟩
    rw [hsplit, hq, show 64 * 2 + r = 64 + (64 + r) by omega,
      Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq,
      hdiv64 k0.toNat _ k0.isLt, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      hdiv64 k1.toNat _ k1.isLt, hdiv_mod2 k2.toNat _ k2.isLt]
  · have hn0 : ¬ (bitIdx >>> 6 = (0 : BitVec 64)) := fun h => by have := h0eq.mp h; omega
    have hn1 : ¬ (bitIdx >>> 6 = (1 : BitVec 64)) := fun h => by have := h1eq.mp h; omega
    have hn2 : ¬ (bitIdx >>> 6 = (2 : BitVec 64)) := fun h => by have := h2eq.mp h; omega
    rw [ite_eq_right hn0, ite_eq_right hn1, ite_eq_right hn2]
    have ⟨h1, h2⟩ := hand1 k3
    refine ⟨h1.trans ?_, h2⟩
    rw [hsplit, hq, show 64 * 3 + r = 64 + (64 + (64 + r)) by omega,
      Nat.pow_add, ← Nat.div_div_eq_div_mul, limbsVal4_eq,
      hdiv64 k0.toNat _ k0.isLt, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      hdiv64 k1.toNat _ k1.isLt, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      hdiv64 k2.toNat _ k2.isLt]

end

end LeanQbe.T.Examples.Crypto.X25519
