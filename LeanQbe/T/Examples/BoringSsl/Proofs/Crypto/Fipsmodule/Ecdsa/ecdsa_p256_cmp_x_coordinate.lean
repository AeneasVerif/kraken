/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc WP Proof for `ecdsa_p256_cmp_x_coordinate`

Proves `ecdsa_p256_cmp_x_coordinate_wp` against `ecdsaP256CmpXCoordinateSpec ro`, refining
`Ref.ecdsaCmpXCoordMont` (inversion-free Montgomery-domain Jacobian x-coordinate check modulo
`n256`, including the `< 2^-128` `r + n256 < p256` wrap case).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option maxRecDepth 4096
-- preflight: allow-maxhb: Jacobian inversion-free X/Z^2 comparison WP proof (r and r+n256)
set_option maxHeartbeats 800000

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

private theorem one32_eq_bytes64 :
    (List.replicate 32 (0 : UInt8)).set 0 1 = bytes64 [1#64, 0#64, 0#64, 0#64] := by decide

private theorem limbsVal_one4 : limbsVal [1#64, 0#64, 0#64, 0#64] = 1 := by decide

private theorem limbsVal_n256Limbs : limbsVal (limbs64ToBv n256Limbs) = n256 := by decide

private def rnAddChain (rs ns : List (BitVec 64)) : Nat → List (BitVec 64) × Nat
  | 0 => ([], 0)
  | i + 1 =>
    let (acc, c) := rnAddChain rs ns i
    let ri := rs.getD i 0#64
    let ni := ns.getD i 0#64
    let s1 := ri + ni
    let c1 : Nat := if s1.ult ri then 1 else 0
    let s2 := s1 + BitVec.ofNat 64 c
    let c2 : Nat := if s2.ult s1 then 1 else 0
    (acc ++ [s2], if c1 = 1 ∨ c2 = 1 then 1 else 0)

private theorem limbsVal_append_singleton (xs : List (BitVec 64)) (x : BitVec 64) :
    limbsVal (xs ++ [x]) = limbsVal xs + x.toNat * 2 ^ (64 * xs.length) := by
  induction xs with
  | nil => simp [limbsVal]
  | cons a tl iht =>
    rw [List.cons_append, limbsVal, limbsVal, List.length_cons, iht, Nat.mul_add, ← Nat.add_assoc]
    apply congrArg (a.toNat + 2 ^ 64 * limbsVal tl + ·)
    rw [Nat.mul_left_comm, ← Nat.pow_add]
    apply congrArg (x.toNat * 2 ^ ·); omega

private theorem rnAddChain_spec (rs ns : List (BitVec 64)) (hrs : rs.length = 4)
    (hns : ns.length = 4) :
    ∀ k ≤ 4, (rnAddChain rs ns k).1.length = k ∧ (rnAddChain rs ns k).2 ≤ 1 ∧
      limbsVal (rnAddChain rs ns k).1 + (rnAddChain rs ns k).2 * 2 ^ (64 * k) =
        limbsVal (rs.take k) + limbsVal (ns.take k) := by
  intro k; induction k with
  | zero => intro _; simp [rnAddChain]
  | succ k ih =>
    intro hk
    obtain ⟨hl, hcLe, hsum⟩ := ih (by omega)
    have hEq : rnAddChain rs ns (k + 1) =
        let (acc, c) := rnAddChain rs ns k
        let ri := rs.getD k 0#64
        let ni := ns.getD k 0#64
        let s1 := ri + ni
        let c1 : Nat := if s1.ult ri then 1 else 0
        let s2 := s1 + BitVec.ofNat 64 c
        let c2 : Nat := if s2.ult s1 then 1 else 0
        (acc ++ [s2], if c1 = 1 ∨ c2 = 1 then 1 else 0) := rfl
    rw [hEq]
    cases hprev : rnAddChain rs ns k with
    | mk acc ck =>
      rw [hprev] at hl hcLe hsum
      dsimp only
      let rk := rs.getD k 0#64
      let nk := ns.getD k 0#64
      let cBv := BitVec.ofNat 64 ck
      have hcBvLe : cBv.toNat ≤ 1 := by
        simp [cBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ck < 2 ^ 64)]; exact hcLe
      have hstep := bv64_add_carry_step rk nk cBv hcBvLe
      have hcBvEq : cBv.toNat = ck := by
        simp [cBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ck < 2 ^ 64)]
      have hkRs : k < rs.length := by omega
      have hkNs : k < ns.length := by omega
      have hrc : rk = rs[k]'hkRs := by
        dsimp only [rk]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkRs]; rfl
      have hnc : nk = ns[k]'hkNs := by
        dsimp only [nk]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkNs]; rfl
      have hc12 : (if (if (rk + nk).ult rk = true then 1 else 0) = 1 ∨
          (if ((rk + nk) + cBv).ult (rk + nk) = true then 1 else 0) = 1 then 1 else 0) =
          ((if (rk + nk).ult rk = true then 1#64 else 0#64) |||
           (if ((rk + nk) + cBv).ult (rk + nk) = true then 1#64 else 0#64)).toNat := by
        cases (rk + nk).ult rk <;> cases ((rk + nk) + cBv).ult (rk + nk) <;> decide
      have hcarryLe : (if (if (rk + nk).ult rk = true then 1 else 0) = 1 ∨
          (if ((rk + nk) + cBv).ult (rk + nk) = true then 1 else 0) = 1 then 1 else 0) ≤ 1 := by
        cases (rk + nk).ult rk <;> cases ((rk + nk) + cBv).ult (rk + nk) <;> decide
      refine ⟨by simp [hl], hcarryLe, ?_⟩
      rw [limbsVal_append_singleton, hl, List.take_succ_eq_append_getElem hkRs,
        List.take_succ_eq_append_getElem hkNs, limbsVal_append_singleton, limbsVal_append_singleton,
        List.length_take_of_le (by omega), List.length_take_of_le (by omega), ← hrc, ← hnc]
      have hpow : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
        rw [← Nat.pow_add]; apply congrArg (2 ^ ·); omega
      have hstep1 : (rk + nk + cBv).toNat +
          2 ^ 64 * ((if (rk + nk).ult rk = true then 1#64 else 0#64) |||
            if (rk + nk + cBv).ult (rk + nk) = true then 1#64 else 0#64).toNat =
          rk.toNat + nk.toNat + ck := by
        have hsum0 := congrArg (fun p => p.1 + 2 ^ 64 * p.2) hstep
        dsimp only [addCarry64] at hsum0
        rw [hcBvEq] at hsum0
        rw [hsum0, Nat.add_comm ((ck + rk.toNat + nk.toNat) % 2 ^ 64), Nat.div_add_mod]; omega
      have hEq1 : (if (if (rk + nk).ult rk = true then 1 else 0) = 1 ∨
          (if (rk + nk + cBv).ult (rk + nk) = true then 1 else 0) = 1 then 1 else 0) *
          2 ^ (64 * (k + 1)) =
          (2 ^ 64 * ((if (rk + nk).ult rk = true then 1#64 else 0#64) |||
            if (rk + nk + cBv).ult (rk + nk) = true then 1#64 else 0#64).toNat) * 2 ^ (64 * k) := by
        rw [hc12, hpow]; ac_rfl
      rw [hEq1, Nat.add_assoc (limbsVal acc), ← Nat.add_mul, hstep1, Nat.add_mul, Nat.add_mul]
      let P := 2 ^ (64 * k)
      change limbsVal acc + (rk.toNat * P + nk.toNat * P + ck * P) =
        limbsVal (rs.take k) + rk.toNat * P + (limbsVal (ns.take k) + nk.toNat * P)
      have hsum' : limbsVal acc + ck * P = limbsVal (rs.take k) + limbsVal (ns.take k) := hsum
      omega

private theorem p256_sqr_disj_step {ro : RoState} {Γ : Env} {X : XPost}
    {pOut pIn : BitVec 64} {oldOut inLs : List (BitVec 64)} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hSqr : Γ.Has "p256_sqr" p256SqrSpec)
    (holdL : oldOut.length = 4) (hinL : inLs.length = 4) (hinLt : limbsVal inLs < p256)
    (hm0 : (array64 pOut oldOut ⋆ array64 pIn inLs ⋆ F) m0) (hd0 : m0.inter ro.mem = ∅) :
    ∃ P E,
      Γ "p256_sqr" [i64, i64] [] (pOut, pIn, ()) m0 P E ∧
      (∀ r m1, P r m1 → ∃ res : List (BitVec 64), res.length = 4 ∧
        limbsVal res = montSqr (limbsVal inLs) ∧ limbsVal res < p256 ∧
        (array64 pOut res ⋆ array64 pIn inLs ⋆ F) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hm0 : ((array64 pIn inLs ⋆ F) ⋆
    array64 pOut oldOut) m0)
  obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmFP : (F ⋆ array64 pIn inLs) mF)
  have hm0At := array64_to_bytes_sep (xs := oldOut) (by rw [holdL]; decide) (by fperm hmFEq)
  have hm0Sp : (array64 pOut oldOut ⋆ array64 pIn inLs ⋆ Eq mR) m0 := by
    have h := sep_subst_eq_l hmFEq hmREq; fperm h
  refine ⟨fun _ m1 => ∃ res : List (BitVec 64), res.length = 4 ∧
      limbsVal res = montSqr (limbsVal inLs) ∧ limbsVal res < p256 ∧
      (array64 pOut res ⋆ array64 pIn inLs ⋆ Eq mR) m1, X,
    hSqr _ _ _ _ (Or.inl ⟨inLs, oldOut, Eq mR, hinL, holdL,
      Nat.lt_trans hinLt (by decide : p256 < 2 ^ 256 - 2 ^ 223), hm0Sp,
      fun res m1 hresL hrel hm1 => ⟨res, hresL, hrel.2.2.1, hrel.2.1, by fperm hm1⟩⟩),
    fun ⟨⟩ m1 ⟨res, hresL, hresV, hresLt, hm1⟩ => by
      have hm1F : (array64 pOut res ⋆ Eq mF) m1 := by
        have hEqF : ∀ mx, (array64 pIn inLs ⋆ Eq mR) mx → Eq mF mx := fun mx hmx =>
          sep_array64_eq_det (by rw [hinL]; decide) (by fperm hmREq) hmx
        have h := sep_mono hEqF (by fperm hm1 : ((array64 pIn inLs ⋆ Eq mR) ⋆ array64 pOut res) m1)
        fperm h
      have hd1 := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, holdL, hresL])
        hd0 hm0At (array64_to_bytes_sep (xs := res) (by rw [hresL]; decide) hm1F)
      have hm1' := sep_subst_eq_l (by fperm hm1F : (Eq mF ⋆ array64 pOut res) m1) hmFP
      exact ⟨res, hresL, hresV, hresLt, by fperm hm1', hd1⟩,
    fun _ _ _ _ hx => hx⟩

private theorem p256_mul_disj_step {ro : RoState} {Γ : Env} {X : XPost}
    {pOut pA pB : BitVec 64} {oldOut as bs : List (BitVec 64)} {F : Mem 64 → Prop} {m0 : Mem 64}
    (hMul : Γ.Has "p256_mul" p256MulSpec)
    (holdL : oldOut.length = 4) (haL : as.length = 4) (hbL : bs.length = 4)
    (haLt : limbsVal as < p256) (hbLt : limbsVal bs < p256)
    (hm0 : (array64 pOut oldOut ⋆ array64 pA as ⋆ array64 pB bs ⋆ F) m0)
    (hd0 : m0.inter ro.mem = ∅) :
    ∃ P E,
      Γ "p256_mul" [i64, i64, i64] [] (pOut, pA, pB, ()) m0 P E ∧
      (∀ r m1, P r m1 → ∃ res : List (BitVec 64), res.length = 4 ∧
        limbsVal res = montMul (limbsVal as) (limbsVal bs) ∧ limbsVal res < p256 ∧
        (array64 pOut res ⋆ array64 pA as ⋆ array64 pB bs ⋆ F) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hm0 :
    ((array64 pA as ⋆ array64 pB bs ⋆ F) ⋆ array64 pOut oldOut) m0)
  obtain ⟨mNoA, hmNoAEq, hmNoAP⟩ := sep_exists_split (by fperm hmFP : ((array64 pB bs ⋆ F) ⋆
    array64 pA as) mF)
  obtain ⟨mR, hmREq, hmRP⟩ := sep_exists_split (by fperm hmNoAP : (F ⋆ array64 pB bs) mNoA)
  have hm0At := array64_to_bytes_sep (xs := oldOut) (by rw [holdL]; decide) (by fperm hmFEq)
  have hm0Sp : (array64 pOut oldOut ⋆ array64 pA as ⋆ array64 pB bs ⋆ Eq mR) m0 := by
    have h1 := sep_subst_eq_l hmNoAEq hmREq
    have h2 := sep_subst_eq_l hmFEq h1; fperm h2
  refine ⟨fun _ m1 => ∃ res : List (BitVec 64), res.length = 4 ∧
      limbsVal res = montMul (limbsVal as) (limbsVal bs) ∧ limbsVal res < p256 ∧
      (array64 pOut res ⋆ array64 pA as ⋆ array64 pB bs ⋆ Eq mR) m1, X,
    hMul _ _ _ _ (Or.inl ⟨as, bs, oldOut, Eq mR, haL, hbL, holdL, hbLt, hm0Sp,
      fun res m1 hresL hrel hm1 => by
        have ⟨hlt, hval, _⟩ := hrel.2 haLt
        exact ⟨res, hresL, hval, hlt, by fperm hm1⟩⟩),
    fun ⟨⟩ m1 ⟨res, hresL, hresV, hresLt, hm1⟩ => by
      have hm1F : (array64 pOut res ⋆ Eq mF) m1 := by
        have hEqNoA : ∀ mx, (array64 pB bs ⋆ Eq mR) mx → Eq mNoA mx := fun mx hmx =>
          sep_array64_eq_det (by rw [hbL]; decide) (by fperm hmREq) hmx
        have h1 : (array64 pA as ⋆ Eq mNoA ⋆ array64 pOut res) m1 := by
          have h := sep_mono hEqNoA (by fperm hm1 : ((array64 pB bs ⋆ Eq mR) ⋆ (array64 pA as ⋆
            array64 pOut res)) m1)
          fperm h
        have hEqF : ∀ mx, (array64 pA as ⋆ Eq mNoA) mx → Eq mF mx := fun mx hmx =>
          sep_array64_eq_det (by rw [haL]; decide) (by fperm hmNoAEq) hmx
        have h2 := sep_mono hEqF (by fperm h1 : ((array64 pA as ⋆ Eq mNoA) ⋆ array64 pOut res) m1)
        fperm h2
      have hd1 := sep_inter_empty_replace (by rw [bytes64_length, bytes64_length, holdL, hresL])
        hd0 hm0At (array64_to_bytes_sep (xs := res) (by rw [hresL]; decide) hm1F)
      have hm1' := sep_subst_eq_l (by fperm hm1F : (Eq mF ⋆ array64 pOut res) m1) hmFP
      exact ⟨res, hresL, hresV, hresLt, by fperm hm1', hd1⟩,
    fun _ _ _ _ hx => hx⟩

private theorem cx_sext {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n w : Nat} {a : Arg Val (.bits n)}
    {k : Tup Val [.bits w] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (BitVec.signExtend w a.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op1 (.sext n w) a) k) m := hk

private theorem cx_add {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val + b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.add (.bits n)) a b) k) m := hk

private theorem cx_mul {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (a.val * b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.mul (.bits n)) a b) k) m := hk

private theorem cx_cmp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {op : CmpOp} {n : Nat} {a b : Arg Val (.bits n)}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hk : wpRoInd ro Γ Ψ Q X (k (CmpOp.evalBits op a.val b.val, ())) m) :
    wpRoInd ro Γ Ψ Q X (.let_ (op2 (.cmp op (.bits n)) a b) k) m := hk

private theorem cx_call {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs as bs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {P : Post bs} {E : XPost}
    (hc : Γ f as bs (vals args) m P E)
    (hp : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m')
    (he : ∀ g cs xs m', E g cs xs m' → X g cs xs m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m := ⟨P, E, hc, hp, he⟩

private theorem cx_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {c : Arg Val .bool} {t f : Expr Val Cont rs}
    (ht : c.val = true → wpRoInd ro Γ Ψ Q X t m)
    (hf : c.val = false → wpRoInd ro Γ Ψ Q X f m) :
    wpRoInd ro Γ Ψ Q X (.jnz c t f) m := ⟨ht, hf⟩

private theorem cx_jump {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {j : Cont ts} {args : Tup (Arg Val) ts}
    (h : j (vals args) m) : wpRoInd ro Γ Ψ Q X (.jump j args) m := h

private theorem cx_group1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Cont [ts] → Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ K : Cont ts,
      (∀ xs ml, wpRoInd ro Γ Ψ Q X (body (K, ()) xs) ml → K xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (K, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) (fun Ks =>
      Blocks.cons (body Ks) Blocks.nil) entry) m :=
  fun ⟨K, ⟨⟩⟩ hK => h K hK.1

/-- Stage 2 of `ecdsa_p256_cmp_x_coordinate`: 4-limb carry-add `rn4 = r4 + n256` and rare
`r + n256 < p256` secondary comparison (`rn_le`, `p256_mul`, `bssl_ct_memeq`), factored as a
standalone kernel barrier (`<= 280` LOC). -/
private theorem cmp_x_stage2 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q7 : Post [i32]} {X7 : XPost} {Q : Post [i32]}
    {pR4 pRN4 pRZ2 pXS pZ2 pOne pZ pOrd : BitVec 64}
    {m m14 : Mem 64} {P : JacPt}
    {rs rs' xstds rz2s z2s one4 : List (BitVec 64)} {rn0 rn1 rn2 rn3 : BitVec 64}
    {MCore R_ord : Mem 64 → Prop} {dRN4 : Cont [i32]}
    (hMeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hMul : Γ.Has "p256_mul" p256MulSpec)
    (hLtP : Γ.Has "ecdsa_fe_lt_p256" (ecdsaFeLtP256Spec ro))
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro))
    (hRo : EcdsaRoOk ro)
    (hOrdAddr : ro.addr "k_p256_order" = some pOrd)
    (hOrdMem : (Eq ((bytes64 (limbs64ToBv n256Limbs)).At pOrd) ⋆ R_ord) ro.mem)
    (hrs'L : rs'.length = 4) (hval' : limbsVal rs' = limbsVal rs)
    (hxs2L : xstds.length = 4) (hxs2V : limbsVal xstds = montMul P.X 1)
    (hrz2L : rz2s.length = 4) (hz2L : z2s.length = 4)
    (hz2V : limbsVal z2s = montSqr P.Z) (hz2Lt : limbsVal z2s < p256)
    (hZm : (P.Z % p256 == 0) = false)
    (hmatch1 : montMul (limbsVal rs) (montSqr P.Z) ≠ montMul P.X 1)
    (hQ : Q (if ecdsaCmpXCoordMont P (limbsVal rs) then 1#32 else 0#32, ()) m)
    (hm14RN : (array64 pRN4 [rn0, rn1, rn2, rn3] ⋆ array64 pR4 rs' ⋆ array64 pXS xstds ⋆
      array64 pRZ2 rz2s ⋆ array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) m14)
    (hd14 : m14.inter ro.mem = ∅)
    (hUnwind7 : ∀ (rc : BitVec 32) (rzCur : List (BitVec 64)) mf, rzCur.length = 4 →
      (region pRN4 32 ⋆ region pR4 32 ⋆ array64 pXS xstds ⋆ array64 pRZ2 rzCur ⋆
        array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) mf →
      Q (rc, ()) m → dRN4 (rc, ()) mf) :
    wpRoInd ro Γ Ψ Q7 X7
      (.group (sig := [[i64, i64]]) (fun Js =>
        Blocks.cons (fun (st : Tup Val [i64, i64]) =>
          .let_ (op2 (.cmp .ult i64) (Arg.var st.2.1) (Arg.imm 4#64)) fun c =>
          .jnz (Arg.var c.1)
            (.let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o1 =>
             .let_ (op2 (.add i64) (Arg.var pR4) (Arg.var o1.1)) fun p1 =>
             .load i64 (Arg.var p1.1) fun r4i =>
             .roAddr "k_p256_order" fun pord =>
             .let_ (op2 (.shl i64) (Arg.var st.2.1) (Arg.imm 3#64)) fun o2 =>
             .let_ (op2 (.add i64) (Arg.var pord) (Arg.var o2.1)) fun p2 =>
             .load i64 (Arg.var p2.1) fun ni =>
             .let_ (op2 (.add i64) (Arg.var r4i) (Arg.var ni)) fun s1 =>
             .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o3 =>
             .let_ (op2 (.add i64) (Arg.var pR4) (Arg.var o3.1)) fun p3 =>
             .load i64 (Arg.var p3.1) fun r4i2 =>
             .let_ (op2 (.cmp .ult i64) (Arg.var s1.1) (Arg.var r4i2)) fun c1b =>
             .let_ (op1 (.ofBool 64) (Arg.var c1b.1)) fun c1 =>
             .let_ (op2 (.add i64) (Arg.var s1.1) (Arg.var st.1)) fun s2 =>
             .let_ (op2 (.cmp .ult i64) (Arg.var s2.1) (Arg.var s1.1)) fun c2b =>
             .let_ (op1 (.ofBool 64) (Arg.var c2b.1)) fun c2 =>
             .let_ (op2 (.mul i64) (Arg.var st.2.1) (Arg.imm 8#64)) fun o4 =>
             .let_ (op2 (.add i64) (Arg.var pRN4) (Arg.var o4.1)) fun p4 =>
             .store (t := i64) (Arg.var s2.1) (Arg.var p4.1)
             (.let_ (op2 (.or i64) (Arg.var c1.1) (Arg.var c2.1)) fun cN =>
              .let_ (op2 (.add i64) (Arg.var st.2.1) (Arg.imm 1#64)) fun iN =>
              .jump Js.1 (Arg.var cN.1, Arg.var iN.1, ())))
            (.group (sig := [[]])
              (fun _ => Blocks.cons (fun _ => .jump dRN4 (Arg.imm 0#32, ())) Blocks.nil)
              (fun Ks =>
                .let_ (op2 (.cmp .eq i64) (Arg.var st.1) (Arg.imm 0#64)) fun ceq0 =>
                .jnz (Arg.var ceq0.1)
                  (.let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun z1 =>
                   .let_ (op2 (.mul i64) (Arg.var z1.1) (Arg.imm 8#64)) fun z2 =>
                   .let_ (op2 (.add i64) (Arg.var pRN4) (Arg.var z2.1)) fun z3 =>
                   .call (as := [i64]) (bs := [i64]) "ecdsa_fe_lt_p256" (Arg.var z3.1, ()) fun lt =>
                   .let_ (op2 (.cmp .eq i64) (Arg.var lt.1) (Arg.imm 1#64)) fun lteq =>
                   .jnz (Arg.var lteq.1)
                     (.stackalloc 32 1
                       (fun pRnLe dRnLe =>
                         .store (t := i64) (Arg.imm 0#64) (Arg.var pRnLe)
                         (ecdsaZeroU64From pRnLe 8 3
                           (.let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun a1 =>
                            .let_ (op2 (.add i64) (Arg.var pRnLe) (Arg.var a1.1)) fun a2 =>
                            .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun b1 =>
                            .let_ (op2 (.mul i64) (Arg.var b1.1) (Arg.imm 8#64)) fun b2 =>
                            .let_ (op2 (.add i64) (Arg.var pRN4) (Arg.var b2.1)) fun b3 =>
                            .call (as := [i64, i64]) (bs := []) "ecdsa_u64x4_to_u8"
                              (Arg.var a2.1, Arg.var b3.1, ()) fun _ =>
                            .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun c1 =>
                            .let_ (op2 (.add i64) (Arg.var pRZ2) (Arg.var c1.1)) fun c2 =>
                            .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun d1 =>
                            .let_ (op2 (.add i64) (Arg.var pRnLe) (Arg.var d1.1)) fun d2 =>
                            .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun e1 =>
                            .let_ (op2 (.add i64) (Arg.var pZ2) (Arg.var e1.1)) fun e2 =>
                            .call (as := [i64, i64, i64]) (bs := []) "p256_mul"
                              (Arg.var c2.1, Arg.var d2.1, Arg.var e2.1, ()) fun _ =>
                            .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun f1 =>
                            .let_ (op2 (.add i64) (Arg.var pRZ2) (Arg.var f1.1)) fun f2 =>
                            .let_ (op1 (.sext 32 64) (Arg.imm 0#32)) fun g1 =>
                            .let_ (op2 (.add i64) (Arg.var pXS) (Arg.var g1.1)) fun g2 =>
                            .call (as := [i64, i64, i64]) (bs := [i64]) "bssl_ct_memeq"
                              (Arg.var f2.1, Arg.var g2.1, Arg.imm 32#64, ()) fun eqr =>
                            .let_ (op2 (.cmp .eq i64) (Arg.var eqr.1) (Arg.imm 1#64)) fun eq1 =>
                            .jnz (Arg.var eq1.1)
                              (.jump dRnLe (Arg.imm 1000#32, Arg.imm 1#32, ()))
                              (.jump dRnLe (Arg.imm 0#32, Arg.imm 0#32, ())))))
                       (fun (r : Tup Val [i32, i32]) =>
                         .let_ (op2 (.cmp .eq i32) (Arg.var r.1) (Arg.imm 0#32)) fun isF =>
                         .jnz (Arg.var isF.1) (.jump Ks.1 ()) (.jump dRN4 (Arg.var r.2.1, ()))))
                     (.jump Ks.1 ()))
                  (.jump Ks.1 ()))))
          Blocks.nil)
        (fun Js => .jump Js.1 (Arg.imm 0#64, Arg.imm 0#64, ()))) m14 := by
  let ns : List (BitVec 64) := limbs64ToBv n256Limbs
  have hse0 : BitVec.signExtend 64 0#32 = 0#64 := by decide
  have hzext : ∀ c : Bool, BitVec.ofNat 64 c.toNat = if c then 1#64 else 0#64 := fun c => by
    cases c <;> rfl
  let Frame7 : Mem 64 → Prop :=
    array64 pR4 rs' ⋆ array64 pXS xstds ⋆ array64 pRZ2 rz2s ⋆ array64 pZ2 z2s ⋆
      array64 pOne one4 ⋆ region pZ 32 ⋆ MCore
  refine wpRoInd_loop_mem (α := Nat)
    (proj := fun i => (BitVec.ofNat 64 (rnAddChain rs' ns i).2, BitVec.ofNat 64 i, ()))
    (μ := fun i => 4 - i)
    (Inv := fun i ml => i ≤ 4 ∧ ml.inter ro.mem = ∅ ∧
      ∃ cur : List (BitVec 64), cur.length = 4 ∧ cur.take i = (rnAddChain rs' ns i).1 ∧
        (array64 pRN4 cur ⋆ Frame7) ml)
    (hentry := fun J hJ =>
      cx_jump (hJ 0 m14 ⟨Nat.zero_le 4, hd14, [rn0, rn1, rn2, rn3], rfl, rfl,
        by unfold Frame7; fperm hm14RN⟩))
    (hbody := fun J i ml ⟨hi, hmd, cur, hcurL, hpref, hml⟩ ih => by
      simp only [Blocks.get]
      refine cx_cmp (cx_jnz ?_ ?_)
      · intro hcond
        have hilt : i < 4 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_true_eq] at hcond
          exact hcond
        dsimp only [wpRoInd, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
          CmpOp.evalBits, i32, i64]
        have hmul8 : BitVec.ofNat 64 i * 8#64 = BitVec.ofNat 64 (8 * i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mul_comm]
        have hshl3 : BitVec.ofNat 64 i <<< ((3#64 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 *
          i) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mul_comm,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
        rw [hmul8, hshl3]
        have hldR := array64_load_idx (ro := ro) (i := i) (by omega)
          (by unfold Frame7 at hml; fperm hml : (array64 pR4 rs' ⋆ _) ml)
        have hbrOrd : BytesReadable ro ml pOrd (bytes64 ns) := Or.inr ⟨hmd, R_ord, hOrdMem⟩
        have hldN := load_u64_of_bytesReadable hbrOrd (i := i) (by show i < 4; omega) (by decide)
        refine ⟨rs'[i]'(by omega), hldR, pOrd, hOrdAddr, ns[i]'(by show i < 4; omega), hldN,
          rs'[i]'(by omega), hldR, ?_⟩
        rw [hzext, hzext]
        let ri := rs'[i]'(by omega)
        let ni := ns[i]'(by show i < 4; omega)
        let s1 := ri + ni
        let s2 := s1 + BitVec.ofNat 64 (rnAddChain rs' ns i).2
        obtain ⟨hst, hm'⟩ := array64_store_idx (i := i) (by omega) s2 hml
        refine ⟨hst, ?_⟩
        have hadd1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hrg : rs'.getD i 0#64 = ri := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        have hng : ns.getD i 0#64 = ni := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
        have hco : ((if s1.ult ri = true then 1#64 else 0#64) |||
            (if s2.ult s1 = true then 1#64 else 0#64)) =
            BitVec.ofNat 64 (rnAddChain rs' ns (i + 1)).2 := by
          dsimp only [rnAddChain]; rw [hrg, hng]
          cases s1.ult ri <;> cases s2.ult s1 <;> decide
        have hpref' : (cur.set i s2).take (i + 1) = (rnAddChain rs' ns (i + 1)).1 := by
          rw [List.take_succ_eq_append_getElem (by simp [hcurL]; omega),
            List.take_set_of_le (Nat.le_refl i), hpref, List.getElem_set_self]
          dsimp only [rnAddChain]; rw [hrg, hng]
        rw [hco, hadd1]
        exact ih (i + 1) _ (by omega) ⟨by omega, storeMem_inter_eq_empty_of_disjoint hmd hst,
          cur.set i s2, by simp [hcurL], hpref', hm'⟩
      · intro hcond
        have hieq : i = 4 := by
          dsimp only [Arg.val, CmpOp.evalBits, BitVec.ult] at hcond
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            show (4#64 : BitVec 64).toNat = 4 from rfl, decide_eq_false_iff_not] at hcond
          omega
        subst hieq
        obtain ⟨hrnL, hc4Le, hsum4⟩ := rnAddChain_spec rs' ns hrs'L rfl 4 (Nat.le_refl 4)
        have hcurEq : cur = (rnAddChain rs' ns 4).1 := by
          rw [← List.take_length (l := cur), hcurL, hpref]
        obtain ⟨rns, c4, hrc4⟩ : ∃ r c, rnAddChain rs' ns 4 = (r, c) := ⟨_, _, rfl⟩
        rw [hrc4] at hrnL hc4Le hsum4 hcurEq
        dsimp only at hrnL hc4Le hsum4 hcurEq
        rw [hcurEq] at hml
        rw [List.take_of_length_le (by rw [hrs'L]; exact Nat.le_refl 4),
          List.take_of_length_le (by show 4 ≤ ns.length; decide),
          hval', limbsVal_n256Limbs] at hsum4
        refine cx_group1 fun K_ret0 hKret0 => ?_
        have hDoRet0 : ∀ (rzCur : List (BitVec 64)) mf, rzCur.length = 4 →
            (array64 pRN4 rns ⋆ array64 pR4 rs' ⋆ array64 pXS xstds ⋆ array64 pRZ2 rzCur ⋆
              array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) mf →
            ecdsaCmpXCoordMont P (limbsVal rs) = false → K_ret0 () mf :=
          fun rzCur mf hrzCL hmf hcmpF => hKret0 () mf (cx_jump (by
            rw [hcmpF] at hQ
            have h1 := array64_to_region_sep (xs := rns) (by rw [hrnL]) (by decide)
              (by fperm hmf : (array64 pRN4 rns ⋆ _) mf)
            have h2 := array64_to_region_sep (xs := rs') (by rw [hrs'L]) (by decide)
              (by fperm h1 : (array64 pR4 rs' ⋆ _) mf)
            exact hUnwind7 0#32 rzCur mf hrzCL (by fperm h2) hQ))
        refine cx_cmp (cx_jnz ?_ ?_)
        · intro hc0B
          have hc0 : c4 = 0 := by
            dsimp only [Arg.val, CmpOp.evalBits] at hc0B
            rw [hrc4] at hc0B; dsimp only at hc0B
            have hbe := of_decide_eq_true hc0B
            have htn := congrArg BitVec.toNat hbe
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hc4Le (by decide : 1 <
              2 ^ 64))] at htn
            exact htn
          have hrnsVal : limbsVal rns = limbsVal rs + n256 := by
            rw [hc0, Nat.zero_mul, Nat.add_zero] at hsum4; exact hsum4
          refine cx_sext (cx_mul (cx_add ?_))
          have hbrRN : BytesReadable ro ml pRN4 (bytes64 rns) :=
            Or.inl ⟨Frame7, array64_to_bytes_sep (by rw [hrnL]; decide) hml⟩
          refine cx_call
            (P := fun r ml' => r.1 = (if limbsVal rns < p256 then 1#64 else 0#64) ∧ ml' = ml)
            (E := X7)
            (by
              dsimp only [vals, Arg.val]
              rw [hse0, show (0#64 : BitVec 64) * 8#64 = 0#64 from rfl, BitVec.add_zero]
              exact hLtP _ _ _ _ ⟨hRo, hmd, rns, hrnL, hbrRN, ⟨rfl, rfl⟩⟩)
            (fun ⟨ltB, ⟨⟩⟩ ml' ⟨hltB, hml'⟩ => ?_) (fun _ _ _ _ hx => hx)
          subst hltB; rw [hml']
          refine cx_cmp (cx_jnz ?_ ?_)
          · intro hlt1
            have hrnsLt : limbsVal rns < p256 := by
              dsimp only [Arg.val, CmpOp.evalBits] at hlt1
              by_cases hlt : limbsVal rns < p256
              · exact hlt
              · simp [hlt] at hlt1
            have hrnp : limbsVal rs + n256 < p256 := hrnsVal ▸ hrnsLt
            refine wpRoInd_sa_z1 32 3 hml hmd fun pRnLe m15 hm15 hd15 dRnLe hdRnLe => ?_
            let X8 : XPost := fun g cs xs mo => (X7 g cs xs ⋆ region pRnLe 32) mo
            refine cx_sext (cx_add (cx_sext (cx_mul (cx_add ?_))))
            obtain ⟨m15F, hm15FEq, hm15FP⟩ := sep_exists_split (by fperm hm15 :
              ((array64 pRN4 rns ⋆ Frame7) ⋆ region pRnLe 32) m15)
            obtain ⟨bsRn0, hbsRn0L, hm15At⟩ := sep_region_to_bytes (by fperm hm15FEq :
              (region pRnLe 32 ⋆ Eq m15F) m15)
            have hfrRN : EcdsaFrameReadable ro m15 (Eq m15F) pRN4 (bytes64 rns) :=
              Or.inl fun mr hmr => by
                subst hmr
                exact ⟨Frame7, array64_to_bytes_sep (by rw [hrnL]; decide) hm15FP⟩
            refine cx_call
              (P := fun _ m16 => (array64 pRnLe rns ⋆ array64 pRN4 rns ⋆ Frame7) m16 ∧
                m16.inter ro.mem = ∅)
              (E := X8)
              (by
                dsimp only [vals, Arg.val]
                simp only [hse0, show (0#64 : BitVec 64) * 8#64 = 0#64 from rfl, BitVec.add_zero]
                exact hToU8 _ _ _ _ ⟨rns, Eq m15F, hrnL, by fperm hm15FEq, hfrRN, fun m16 hm16 => by
                  have hd16 := sep_inter_empty_replace (by rw [hbsRn0L, bytes64_length, hrnL])
                    hd15 hm15At hm16
                  have hm16A := bytes_to_array64_sep (by rw [hrnL]; decide) hm16
                  have hm16' := sep_subst_eq_l (by fperm hm16A : (Eq m15F ⋆
                    array64 pRnLe rns) m16) hm15FP
                  exact ⟨by fperm hm16', hd16⟩⟩)
              (fun ⟨⟩ m16 ⟨hm16, hd16⟩ => ?_) (fun _ _ _ _ hx => hx)
            refine cx_sext (cx_add (cx_sext (cx_add (cx_sext (cx_add ?_)))))
            obtain ⟨P4, E4, hC4, hP4, hE4⟩ := p256_mul_disj_step (ro := ro) (X := X8) hMul
              hrz2L hrnL hz2L hrnsLt hz2Lt
              (by unfold Frame7 at hm16; fperm hm16 :
                (array64 pRZ2 rz2s ⋆ array64 pRnLe rns ⋆ array64 pZ2 z2s ⋆ _) m16) hd16
            refine cx_call (P := P4) (E := E4)
              (by dsimp only [vals, Arg.val]; simp only [hse0, BitVec.add_zero]; exact hC4)
              (fun ⟨⟩ m17 hm17' => ?_) hE4
            obtain ⟨rz2s', hrz2'L, hrz2'V, hrz2'Lt, hm17, hd17⟩ := hP4 () m17 hm17'
            rw [hrnsVal, hz2V] at hrz2'V
            refine cx_sext (cx_add (cx_sext (cx_add ?_)))
            have hbrRZ2' : BytesReadable ro m17 pRZ2 (bytes64 rz2s') :=
              Or.inl ⟨_, array64_to_bytes_sep (by rw [hrz2'L]; decide)
                (by fperm hm17 : (array64 pRZ2 rz2s' ⋆ _) m17)⟩
            have hbrXS' : BytesReadable ro m17 pXS (bytes64 xstds) :=
              Or.inl ⟨_, array64_to_bytes_sep (by rw [hxs2L]; decide)
                (by fperm hm17 : (array64 pXS xstds ⋆ _) m17)⟩
            refine cx_call
              (P := fun r m18 => r.1 = (if bytes64 rz2s' = bytes64 xstds then 1#64 else 0#64) ∧
                m18 = m17)
              (E := X8)
              (by
                dsimp only [vals, Arg.val]; simp only [hse0, BitVec.add_zero]
                exact hMeq _ _ _ _ ⟨bytes64 rz2s', bytes64 xstds,
                  by rw [bytes64_length, hrz2'L]; decide,
                  by rw [bytes64_length, hxs2L]; decide, hbrRZ2', hbrXS', ⟨rfl, rfl⟩⟩)
              (fun ⟨eq2, ⟨⟩⟩ m18 ⟨heq2, hm18⟩ => ?_) (fun _ _ _ _ hx => hx)
            subst heq2; rw [hm18]
            have hregRnLe : ((array64 pRN4 rns ⋆ array64 pR4 rs' ⋆ array64 pXS xstds ⋆
                array64 pRZ2 rz2s' ⋆ array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) ⋆
                region pRnLe 32) m17 := by
              have h1 := array64_to_region_sep (xs := rns) (by rw [hrnL]) (by decide)
                (by fperm hm17 : (array64 pRnLe rns ⋆ _) m17)
              fperm h1
            refine cx_cmp (cx_jnz ?_ ?_)
            · intro hmeqT
              have hbeq2 : bytes64 rz2s' = bytes64 xstds := by
                dsimp only [Arg.val, CmpOp.evalBits] at hmeqT
                by_cases h : bytes64 rz2s' = bytes64 xstds
                · exact h
                · simp [h] at hmeqT
              have hmatch2 : montMul (limbsVal rs + n256) (montSqr P.Z) = montMul P.X 1 := by
                rw [← hrz2'V, ← hxs2V]
                exact (ecdsa_bytes64_eq_iff_limbsVal_eq hrz2'L hxs2L).mp hbeq2
              have hcmpT : ecdsaCmpXCoordMont P (limbsVal rs) = true := by
                unfold ecdsaCmpXCoordMont; simp [hZm, hmatch1, hrnp, hmatch2]
              rw [hcmpT] at hQ
              exact cx_jump (hdRnLe (1000#32, 1#32, ()) m17 _ hregRnLe fun mB hmB =>
                cx_cmp (cx_jnz (fun ht => absurd ht (by decide)) fun _ => cx_jump (by
                  have h1b := array64_to_region_sep (xs := rns) (by rw [hrnL]) (by decide)
                    (by fperm hmB : (array64 pRN4 rns ⋆ _) mB)
                  have h2b := array64_to_region_sep (xs := rs') (by rw [hrs'L]) (by decide)
                    (by fperm h1b : (array64 pR4 rs' ⋆ _) mB)
                  exact hUnwind7 1#32 rz2s' mB hrz2'L (by fperm h2b) hQ)))
            · intro hmeqF
              have hbne2 : bytes64 rz2s' ≠ bytes64 xstds := by
                intro h; dsimp only [Arg.val, CmpOp.evalBits] at hmeqF; simp [h] at hmeqF
              have hmatch2 : montMul (limbsVal rs + n256) (montSqr P.Z) ≠ montMul P.X 1 := fun h =>
                hbne2 ((ecdsa_bytes64_eq_iff_limbsVal_eq hrz2'L hxs2L).mpr
                  (by rw [hrz2'V, hxs2V]; exact h))
              have hcmpF : ecdsaCmpXCoordMont P (limbsVal rs) = false := by
                unfold ecdsaCmpXCoordMont; simp [hZm, hmatch1, hrnp, hmatch2]
              exact cx_jump (hdRnLe (0#32, 0#32, ()) m17 _ hregRnLe fun mA hmA =>
                cx_cmp (cx_jnz (fun _ => cx_jump (hDoRet0 rz2s' mA hrz2'L hmA hcmpF))
                  (fun hf => absurd hf (by decide))))
          · intro hlt0
            have hrnp : ¬ (limbsVal rs + n256 < p256) := by
              intro h; dsimp only [Arg.val, CmpOp.evalBits] at hlt0
              have hrnsLt : limbsVal rns < p256 := hrnsVal ▸ h; simp [hrnsLt] at hlt0
            have hcmpF : ecdsaCmpXCoordMont P (limbsVal rs) = false := by
              unfold ecdsaCmpXCoordMont; simp [hZm, hmatch1, hrnp]
            exact cx_jump (hDoRet0 rz2s ml hrz2L (by unfold Frame7 at hml; fperm hml) hcmpF)
        · intro hc0F
          have hc1 : c4 = 1 := by
            dsimp only [Arg.val, CmpOp.evalBits] at hc0F
            rw [hrc4] at hc0F; dsimp only at hc0F
            by_cases h0 : c4 = 0
            · subst h0; simp at hc0F
            · omega
          have hrnp : ¬ (limbsVal rs + n256 < p256) := by
            have hp256Lt : p256 < 2 ^ (64 * 4) := by decide
            rw [hc1, Nat.one_mul] at hsum4
            intro hlt
            have h1 : 2 ^ (64 * 4) ≤ limbsVal rs + n256 := hsum4 ▸ Nat.le_add_left _ _
            exact Nat.not_lt_of_ge h1 (Nat.lt_trans hlt hp256Lt)
          have hcmpF : ecdsaCmpXCoordMont P (limbsVal rs) = false := by
            unfold ecdsaCmpXCoordMont; simp [hZm, hmatch1, hrnp]
          exact cx_jump (hDoRet0 rz2s ml hrz2L (by unfold Frame7 at hml; fperm hml) hcmpF))

/-- Canonical FrameCalc V2.9 WP proof for `ecdsa_p256_cmp_x_coordinate`. -/
public theorem ecdsa_p256_cmp_x_coordinate_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMz : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hMeq : Γ.Has "bssl_ct_memeq" (bsslCtMemeqSpec ro))
    (hSqr : Γ.Has "p256_sqr" p256SqrSpec)
    (hMul : Γ.Has "p256_mul" p256MulSpec)
    (hToU64 : Γ.Has "ecdsa_u8_to_u64x4" (ecdsaU8ToU64x4Spec ro))
    (hLtP : Γ.Has "ecdsa_fe_lt_p256" (ecdsaFeLtP256Spec ro))
    (hToU8 : Γ.Has "ecdsa_u64x4_to_u8" (ecdsaU64x4ToU8Spec ro)) :
    ∀ a m Q X, ecdsaP256CmpXCoordinateSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ ecdsa_p256_cmp_x_coordinate_body a m Q X := by
  rintro ⟨jacPtr, rPtr, ⟨⟩⟩ m Q X ⟨hRo, hdisj, P, rs, R, hrsL, hr1, hrn, hm0, hQ⟩
  obtain ⟨mJac, hmJacEq, hmJac⟩ := sep_exists_split (by fperm hm0 :
    (EcdsaJacMem jacPtr P ⋆ (array64 rPtr rs ⋆ R)) m)
  obtain ⟨mXY, mZ, huJac, hdJac, hXY, ⟨zs, hzsL, hzsV, hPZlt, hmZ⟩⟩ := sep_iff.mp hmJac
  obtain ⟨mX, mY, huXY, hdXY, ⟨xs, hxsL, hxsV, hPXlt, hmX⟩, ⟨ys, hysL, hysV, hPYlt, hmY⟩⟩ :=
    sep_iff.mp hXY
  have hmUnp : (array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys ⋆
      array64 (jacPtr + 64#64) zs ⋆ array64 rPtr rs ⋆ R) m := by
    have h1 : (array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys) mXY :=
      sep_iff.mpr ⟨mX, mY, huXY, hdXY, hmX, hmY⟩
    have h2 : ((array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys) ⋆
        array64 (jacPtr + 64#64) zs) mJac :=
      sep_iff.mpr ⟨mXY, mZ, huJac, hdJac, h1, hmZ⟩
    have h3 := sep_subst_eq_l hmJacEq h2
    fperm h3
  -- Deterministic decomposition of `m` into its 4 `array64`s + `Eq mR`:
  obtain ⟨m1R, hm1REq, hm1RP⟩ := sep_exists_split (by fperm hmUnp :
    ((array64 (jacPtr + 32#64) ys ⋆ array64 (jacPtr + 64#64) zs ⋆ array64 rPtr rs ⋆ R) ⋆
      array64 jacPtr xs) m)
  obtain ⟨m2R, hm2REq, hm2RP⟩ := sep_exists_split (by fperm hm1RP :
    ((array64 (jacPtr + 64#64) zs ⋆ array64 rPtr rs ⋆ R) ⋆ array64 (jacPtr + 32#64) ys) m1R)
  obtain ⟨m3R, hm3REq, hm3RP⟩ := sep_exists_split (by fperm hm2RP :
    ((array64 rPtr rs ⋆ R) ⋆ array64 (jacPtr + 64#64) zs) m2R)
  obtain ⟨mR, hmREq, _⟩ := sep_exists_split (by fperm hm3RP : (R ⋆ array64 rPtr rs) m3R)
  have hmDet : (array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys ⋆
      array64 (jacPtr + 64#64) zs ⋆ array64 rPtr rs ⋆ Eq mR) m := by
    have h1 := sep_subst_eq_l hm3REq hmREq
    have h2 := sep_subst_eq_l hm2REq h1
    have h3 := sep_subst_eq_l hm1REq h2; fperm h3
  have hBackM : ∀ mx, (array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys ⋆
      array64 (jacPtr + 64#64) zs ⋆ array64 rPtr rs ⋆ Eq mR) mx → Eq m mx := by
    intro mx hmx
    have h1 : (array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys ⋆
        array64 (jacPtr + 64#64) zs ⋆ Eq m3R) mx := by
      have hf : ∀ m', (array64 rPtr rs ⋆ Eq mR) m' → Eq m3R m' := fun m' hm' =>
        sep_array64_eq_det (by rw [hrsL]; decide) (by fperm hmREq) hm'
      have h := sep_mono hf (by fperm hmx : ((array64 rPtr rs ⋆ Eq mR) ⋆ _) mx); fperm h
    have h2 : (array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys ⋆ Eq m2R) mx := by
      have hf : ∀ m', (array64 (jacPtr + 64#64) zs ⋆ Eq m3R) m' → Eq m2R m' := fun m' hm' =>
        sep_array64_eq_det (by rw [hzsL]; decide) (by fperm hm3REq) hm'
      have h := sep_mono hf (by fperm h1 : ((array64 (jacPtr + 64#64) zs ⋆ Eq m3R) ⋆ _) mx); fperm h
    have h3 : (array64 jacPtr xs ⋆ Eq m1R) mx := by
      have hf : ∀ m', (array64 (jacPtr + 32#64) ys ⋆ Eq m2R) m' → Eq m1R m' := fun m' hm' =>
        sep_array64_eq_det (by rw [hysL]; decide) (by fperm hm2REq) hm'
      have h := sep_mono hf (by fperm h2 : ((array64 (jacPtr + 32#64) ys ⋆ Eq m2R) ⋆ _) mx); fperm h
    exact sep_array64_eq_det (by rw [hxsL]; decide) (by fperm hm1REq) h3
  let MCore : Mem 64 → Prop :=
    array64 jacPtr xs ⋆ array64 (jacPtr + 32#64) ys ⋆ array64 (jacPtr + 64#64) zs ⋆
      array64 rPtr rs ⋆ Eq mR
  have hrp : limbsVal rs < p256 := Nat.lt_trans hrn n256_lt_p256
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  obtain ⟨pOrd, R_ord, hOrdAddr, _, hOrdMem⟩ := hRo.order
  unfold Func.wpRoInd ecdsa_p256_cmp_x_coordinate_body
  -- 1. Stackalloc `zero32[32]`
  refine wpRoInd_sa_z1 32 3 (H := Eq m) rfl hdisj fun pZ m1 hm1 hd1 dZ hdZ => ?_
  let X1 : XPost := fun g cs xs mo => (X g cs xs ⋆ region pZ 32) mo
  iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
    lift2, i32, i64])
  rw [hse0, BitVec.add_zero]
  obtain ⟨bsZ0, hbsZ0L, hm1At⟩ := sep_region_to_bytes hm1
  refine ⟨fun _ m2 => (Eq ((List.replicate 32 (0 : UInt8)).At pZ) ⋆ Eq m) m2 ∧
      m2.inter ro.mem = ∅, X1,
    hMz _ _ _ _ ⟨Eq m, hm1, fun m2 hm2 => by
      rw [show (32 : BitVec 64).toNat = 32 from rfl] at hm2
      exact ⟨hm2, sep_inter_empty_replace (by rw [hbsZ0L, List.length_replicate]) hd1 hm1At hm2⟩⟩,
    fun ⟨⟩ m2 ⟨hm2, hd2⟩ => ?_, fun _ _ _ _ hx => hx⟩
  iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
    lift2, i32, i64])
  rw [hse0, BitVec.add_zero]
  have hm2Unp := sep_subst_eq_l (by fperm hm2 : (Eq m ⋆
    Eq ((List.replicate 32 (0 : UInt8)).At pZ)) m2) hmDet
  have hbrZ : BytesReadable ro m2 (jacPtr + 64#64) (bytes64 zs) :=
    Or.inl ⟨_, array64_to_bytes_sep (by rw [hzsL]; decide) (by fperm hm2Unp : (array64 (jacPtr +
      64#64) zs ⋆ _) m2)⟩
  have hbrZ0 : BytesReadable ro m2 pZ (List.replicate 32 (0 : UInt8)) :=
    Or.inl ⟨Eq m, hm2⟩
  refine ⟨fun r m3 => r.1 = (if bytes64 zs = List.replicate 32 (0 : UInt8) then 1#64 else 0#64) ∧
      m3 = m2, X1,
    hMeq _ _ _ _ ⟨bytes64 zs, List.replicate 32 0, by rw [bytes64_length, hzsL]; decide,
      by rw [List.length_replicate]; rfl, hbrZ, hbrZ0, ⟨rfl, rfl⟩⟩,
    fun ⟨eqZ, ⟨⟩⟩ m3 ⟨heqZ, hm3⟩ => ?_, fun _ _ _ _ hx => hx⟩
  subst heqZ; rw [hm3]
  iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64])
  by_cases hPZ0 : P.Z = 0
  · have hzeq : bytes64 zs = List.replicate 32 (0 : UInt8) :=
      (ecdsa_bytes64_eq_zeros_iff hzsL).mpr (hzsV.trans hPZ0)
    simp only [hzeq, ↓reduceIte]
    refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
    rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
    have hcmpF : ecdsaCmpXCoordMont P (limbsVal rs) = false := by
      unfold ecdsaCmpXCoordMont; simp [hPZ0]
    rw [hcmpF] at hQ
    have hregZ : (Eq m ⋆ region pZ 32) m2 := by
      have h1 := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32)
        (by rw [List.length_replicate]) hm2
      fperm h1
    exact hdZ (0#32, ()) m2 (Eq m) hregZ fun m' hm' => by subst hm'; exact hQ
  · have hzne : bytes64 zs ≠ List.replicate 32 (0 : UInt8) := fun h =>
      hPZ0 (hzsV.symm.trans ((ecdsa_bytes64_eq_zeros_iff hzsL).mp h))
    simp only [hzne, ↓reduceIte]
    refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
    have hm2R : (region pZ 32 ⋆ MCore) m2 := by
      have h1 := eq_At_to_region_sep (bs := List.replicate 32 0) (n := 32)
        (by rw [List.length_replicate]) hm2
      have h2 := sep_subst_eq_l (by fperm h1 : (Eq m ⋆ region pZ 32) m2) hmDet; fperm h2
    -- 2. Stackalloc `z2_mont[32]`, `r_z2[32]`, `x_std[32]`, `one32[32]`
    refine wpRoInd_sa_z1 32 3 hm2R hd2 fun pZ2 m3 hm3 hd3 dZ2 hdZ2 => ?_
    refine wpRoInd_sa_z1 32 3 hm3 hd3 fun pRZ2 m4 hm4 hd4 dRZ2 hdRZ2 => ?_
    refine wpRoInd_sa_z1 32 3 hm4 hd4 fun pXS m5 hm5 hd5 dXS hdXS => ?_
    refine wpRoInd_sa_z1 32 3 hm5 hd5 fun pOne m6 hm6 hd6 dOne hdOne => ?_
    let X5 : XPost := fun g cs xs mo =>
      (((((X1 g cs xs ⋆ region pZ2 32) ⋆ region pRZ2 32) ⋆ region pXS 32) ⋆ region pOne 32)) mo
    have hUnwind5 : ∀ (rc : BitVec 32) mf,
        (MCore ⋆ region pZ 32 ⋆ region pZ2 32 ⋆ region pRZ2 32 ⋆ region pXS 32 ⋆
          region pOne 32) mf →
        Q (rc, ()) m → dOne (rc, ()) mf := fun rc mf hmf hq => by
      exact hdOne (rc, ()) mf (MCore ⋆ region pZ 32 ⋆ region pZ2 32 ⋆ region pRZ2 32 ⋆
        region pXS 32)
        (by fperm hmf) fun mA hmA => by
        rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
        exact hdXS (rc, ()) mA (MCore ⋆ region pZ 32 ⋆ region pZ2 32 ⋆ region pRZ2 32)
          (by fperm hmA) fun mB hmB => by
          rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
          exact hdRZ2 (rc, ()) mB (MCore ⋆ region pZ 32 ⋆ region pZ2 32)
            (by fperm hmB) fun mC hmC => by
            rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
            exact hdZ2 (rc, ()) mC (MCore ⋆ region pZ 32) (by fperm hmC) fun mD hmD => by
              rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
              exact hdZ (rc, ()) mD (Eq m) (sep_mono hBackM hmD) fun mE hmE =>
                by subst hmE; exact hq
    -- `bssl_memzero_u8(pOne, 32)` + `one32[0] = 1`
    iterate 3 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
      lift2, i32, i64])
    rw [hse0, BitVec.add_zero]
    obtain ⟨m6F, hm6FEq, hm6FP⟩ := sep_exists_split (by fperm hm6 :
      ((region pXS 32 ⋆ region pRZ2 32 ⋆ region pZ2 32 ⋆ region pZ 32 ⋆ MCore) ⋆ region pOne 32) m6)
    obtain ⟨bsO0, hbsO0L, hm6At⟩ := sep_region_to_bytes (by fperm hm6FEq : (region pOne 32 ⋆
      Eq m6F) m6)
    refine ⟨fun _ m7 => (Eq ((List.replicate 32 (0 : UInt8)).At pOne) ⋆ Eq m6F) m7 ∧
        m7.inter ro.mem = ∅, X5,
      hMz _ _ _ _ ⟨Eq m6F, by fperm hm6FEq, fun m7 hm7 => by
        rw [show (32 : BitVec 64).toNat = 32 from rfl] at hm7
        exact ⟨hm7, sep_inter_empty_replace (by rw [hbsO0L, List.length_replicate]) hd6 hm6At hm7⟩⟩,
      fun ⟨⟩ m7 ⟨hm7, hd7⟩ => ?_, fun _ _ _ _ hx => hx⟩
    iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
      lift2, i8, i32, i64])
    rw [hse0, BitVec.add_zero]
    obtain ⟨hsOne, hm8⟩ := Base.store_byte_off pOne (List.replicate 32 (0 : UInt8)) 32 0
      (BitVec.setWidth 8 (1 : BitVec 32)) (Eq m6F) m7 (by rw [List.length_replicate])
      (by decide) (by decide) hm7
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsOne hm8
    have hd8 := storeMem_inter_eq_empty_of_disjoint (v :=
      BitVec.setWidth 8 (1 : BitVec 32)) hd7 hsOne
    refine ⟨hsOne, ?_⟩
    let m8 := storeMem m7 i8 pOne (BitVec.setWidth 8 (1 : BitVec 32))
    let one4 : List (BitVec 64) := [1#64, 0#64, 0#64, 0#64]
    have hm8A : (array64 pOne one4 ⋆ region pXS 32 ⋆ region pRZ2 32 ⋆ region pZ2 32 ⋆
        region pZ 32 ⋆ MCore) m8 := by
      have hone32 : (List.replicate 32 (0 : UInt8)).set 0
          (UInt8.ofNat (BitVec.setWidth 8 (1 : BitVec 32)).toNat) =
          bytes64 one4 := by decide
      have h1 : (Eq ((bytes64 one4).At pOne) ⋆ Eq m6F) m8 := by
        rw [← hone32]; exact hm8
      have h2 := bytes_to_array64_sep (by decide) h1
      have h3 := sep_subst_eq_l (by fperm h2 : (Eq m6F ⋆ array64 pOne one4) m8) hm6FP; fperm h3
    obtain ⟨z2a, z2b, z2c, z2d, hm8_z2⟩ := region32_to_array64 (by fperm hm8A : (region pZ2 32 ⋆
      _) m8)
    obtain ⟨rz2a, rz2b, rz2c, rz2d, hm8_rz2⟩ :=
      region32_to_array64 (by fperm hm8_z2 : (region pRZ2 32 ⋆ _) m8)
    obtain ⟨xsa, xsb, xsc, xsd, hm8_xs⟩ := region32_to_array64 (by fperm hm8_rz2 : (region pXS 32 ⋆
      _) m8)
    -- 3. `p256_sqr(pZ2, jacPtr + 64)`
    iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
      lift2, i32, i64])
    rw [hse0, BitVec.add_zero]
    obtain ⟨P1, E1, hC1, hP1, hE1⟩ := p256_sqr_disj_step (ro := ro) (X := X5) hSqr rfl hzsL
      (by rw [hzsV]; exact hPZlt)
      (by unfold MCore at hm8_xs; fperm hm8_xs : (array64 pZ2 _ ⋆ array64 (jacPtr + 64#64) zs ⋆
        _) m8) hd8
    refine ⟨P1, E1, hC1, fun ⟨⟩ m9 hm9' => ?_, hE1⟩
    obtain ⟨z2s, hz2L, hz2V, hz2Lt, hm9, hd9⟩ := hP1 () m9 hm9'
    rw [hzsV] at hz2V
    -- 4. `p256_mul(pRZ2, rPtr, pZ2)`
    iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
      lift2, i32, i64])
    rw [hse0]; repeat rw [BitVec.add_zero]
    obtain ⟨P2, E2, hC2, hP2, hE2⟩ := p256_mul_disj_step (ro := ro) (X := X5) hMul rfl hrsL hz2L
      hrp hz2Lt (by fperm hm9 : (array64 pRZ2 _ ⋆ array64 rPtr rs ⋆ array64 pZ2 z2s ⋆ _) m9) hd9
    refine ⟨P2, E2, hC2, fun ⟨⟩ m10 hm10' => ?_, hE2⟩
    obtain ⟨rz2s, hrz2L, hrz2V, hrz2Lt, hm10, hd10⟩ := hP2 () m10 hm10'
    rw [hz2V] at hrz2V
    -- 5. `p256_mul(pXS, jacPtr, pOne)`
    iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
      lift2, i32, i64])
    rw [hse0]; repeat rw [BitVec.add_zero]
    obtain ⟨P3, E3, hC3, hP3, hE3⟩ := p256_mul_disj_step (ro := ro) (X := X5) hMul rfl hxsL rfl
      (by rw [hxsV]; exact hPXlt) (by rw [limbsVal_one4]; decide)
      (by fperm hm10 : (array64 pXS _ ⋆ array64 jacPtr xs ⋆ array64 pOne one4 ⋆ _) m10) hd10
    refine ⟨P3, E3, hC3, fun ⟨⟩ m11 hm11' => ?_, hE3⟩
    obtain ⟨xstds, hxs2L, hxs2V, hxs2Lt, hm11, hd11⟩ := hP3 () m11 hm11'
    rw [hxsV, limbsVal_one4] at hxs2V
    -- Helper to collapse `z2s, rz2s, xstds, one4` back to regions for `hUnwind5`
    have hPack5 : ∀ (rzCur : List (BitVec 64)) mf, rzCur.length = 4 →
        (array64 pXS xstds ⋆ array64 pRZ2 rzCur ⋆ array64 pZ2 z2s ⋆ array64 pOne one4 ⋆
          region pZ 32 ⋆ MCore) mf →
        (MCore ⋆ region pZ 32 ⋆ region pZ2 32 ⋆ region pRZ2 32 ⋆ region pXS 32 ⋆
          region pOne 32) mf := by
      intro rzCur mf hrzCL hmf
      have h1 := array64_to_region_sep (xs := xstds) (by rw [hxs2L]) (by decide)
        (by fperm hmf : (array64 pXS xstds ⋆ _) mf)
      have h2 := array64_to_region_sep (xs := rzCur) (by rw [hrzCL]) (by decide)
        (by fperm h1 : (array64 pRZ2 rzCur ⋆ _) mf)
      have h3 := array64_to_region_sep (xs := z2s) (by rw [hz2L]) (by decide)
        (by fperm h2 : (array64 pZ2 z2s ⋆ _) mf)
      have h4 := array64_to_region_sep (xs := one4) (by show 8 * 4 = 32; decide) (by decide)
        (by fperm h3 : (array64 pOne one4 ⋆ _) mf)
      fperm h4
    -- 6. `if (bssl_ct_memeq(pRZ2, pXS, 32) == 1) return 1;`
    iterate 5 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
      lift2, i32, i64])
    rw [hse0]; repeat rw [BitVec.add_zero]
    have hbrRZ2 : BytesReadable ro m11 pRZ2 (bytes64 rz2s) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [hrz2L]; decide) (by fperm hm11 : (array64 pRZ2 rz2s ⋆
        _) m11)⟩
    have hbrXS : BytesReadable ro m11 pXS (bytes64 xstds) :=
      Or.inl ⟨_, array64_to_bytes_sep (by rw [hxs2L]; decide) (by fperm hm11 : (array64 pXS xstds ⋆
        _) m11)⟩
    refine ⟨fun r m12 => r.1 = (if bytes64 rz2s = bytes64 xstds then 1#64 else 0#64) ∧ m12 = m11,
      X5,
      hMeq _ _ _ _ ⟨bytes64 rz2s, bytes64 xstds, by rw [bytes64_length, hrz2L]; decide,
        by rw [bytes64_length, hxs2L]; decide, hbrRZ2, hbrXS, ⟨rfl, rfl⟩⟩,
      fun ⟨eq1, ⟨⟩⟩ m12 ⟨heq1, hm12⟩ => ?_, fun _ _ _ _ hx => hx⟩
    subst heq1; rw [hm12]
    iterate 2 (rw [wpRoInd.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2,
      liftCmp,
      CmpOp.evalBits, i64])
    have hZm : (P.Z % p256 == 0) = false := by
      rw [Nat.mod_eq_of_lt hPZlt]; exact beq_eq_false_iff_ne.mpr hPZ0
    by_cases hmatch1 : montMul (limbsVal rs) (montSqr P.Z) = montMul P.X 1
    · have hbeq1 : bytes64 rz2s = bytes64 xstds :=
        (ecdsa_bytes64_eq_iff_limbsVal_eq hrz2L hxs2L).mpr (by rw [hrz2V, hxs2V]; exact hmatch1)
      simp only [hbeq1, ↓reduceIte]
      refine ⟨fun _ => ?_, fun hf => absurd hf (by decide)⟩
      rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
      have hcmpT : ecdsaCmpXCoordMont P (limbsVal rs) = true := by
        unfold ecdsaCmpXCoordMont; simp [hZm, hmatch1]
      rw [hcmpT] at hQ
      exact hUnwind5 1#32 m11 (hPack5 rz2s m11 hrz2L (by unfold MCore; fperm hm11)) hQ
    · have hbne1 : bytes64 rz2s ≠ bytes64 xstds := fun h =>
        hmatch1 (by
          rw [← hrz2V, ← hxs2V]
          exact (ecdsa_bytes64_eq_iff_limbsVal_eq hrz2L hxs2L).mp h)
      simp only [hbne1, ↓reduceIte]
      refine ⟨fun ht => absurd ht (by decide), fun _ => ?_⟩
      -- 7. Stackalloc `r4[4]` and `rn4[4]`
      have hm11M : (array64 pXS xstds ⋆ array64 pRZ2 rz2s ⋆ array64 pZ2 z2s ⋆
          array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) m11 := by unfold MCore; fperm hm11
      refine wpRoInd_sa_z8 32 3 hm11M hd11 fun pR4 m12 hm12 hd12 dR4 hdR4 => ?_
      refine wpRoInd_sa_z8 32 3 hm12 hd12 fun pRN4 m13 hm13 hd13 dRN4 hdRN4 => ?_
      let X7 : XPost := fun g cs xs mo => ((X5 g cs xs ⋆ region pR4 32) ⋆ region pRN4 32) mo
      have hUnwind7 : ∀ (rc : BitVec 32) (rzCur : List (BitVec 64)) mf, rzCur.length = 4 →
          (region pRN4 32 ⋆ region pR4 32 ⋆ array64 pXS xstds ⋆ array64 pRZ2 rzCur ⋆
            array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) mf →
          Q (rc, ()) m → dRN4 (rc, ()) mf := fun rc rzCur mf hrzCL hmf hq =>
        hdRN4 (rc, ()) mf (region pR4 32 ⋆ array64 pXS xstds ⋆ array64 pRZ2 rzCur ⋆
            array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) (by fperm hmf)
          fun mA hmA => by
          rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
          exact hdR4 (rc, ()) mA (array64 pXS xstds ⋆ array64 pRZ2 rzCur ⋆ array64 pZ2 z2s ⋆
              array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) (by fperm hmA) fun mB hmB => by
            rw [wpRoInd.eq_def]; dsimp only [vals, Arg.val]
            exact hUnwind5 rc mB (hPack5 rzCur mB hrzCL hmB) hq
      -- `ecdsa_u8_to_u64x4(pR4, rPtr)`
      iterate 4 (rw [wpRoInd.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1,
        lift2, i32, i64])
      rw [hse0, show (0#64 : BitVec 64) * (8 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
      obtain ⟨m13F, hm13FEq, hm13FP⟩ := sep_exists_split (by fperm hm13 :
        ((region pRN4 32 ⋆ array64 pXS xstds ⋆ array64 pRZ2 rz2s ⋆ array64 pZ2 z2s ⋆
          array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) ⋆ region pR4 32) m13)
      obtain ⟨bsR40, hbsR40L, hm13At⟩ := sep_region_to_bytes (by fperm hm13FEq : (region pR4 32 ⋆
        Eq m13F) m13)
      have hfrR : EcdsaFrameReadable ro m13 (Eq m13F) rPtr (bytes64 rs) :=
        Or.inl fun mr hmr => by
          subst hmr; unfold MCore at hm13FP
          exact ⟨_, array64_to_bytes_sep (by rw [hrsL]; decide)
            (by fperm hm13FP : (array64 rPtr rs ⋆ _) m13F)⟩
      refine ⟨fun _ m14 => ∃ rs' : List (BitVec 64), rs'.length = 4 ∧ bytes64 rs' = bytes64 rs ∧
          limbsVal rs' = limbsVal rs ∧ (array64 pR4 rs' ⋆ Eq m13F) m14 ∧ m14.inter ro.mem = ∅, X7,
        hToU64 _ _ _ _ ⟨bytes64 rs, Eq m13F, by rw [bytes64_length, hrsL], by fperm hm13FEq, hfrR,
          fun rs' m14 hrs'L hbytes' hval' hm14 => by
            have hd14 := sep_inter_empty_replace (by rw [hbsR40L, bytes64_length,
              hrs'L]) hd13 hm13At
              (array64_to_bytes_sep (xs := rs') (by rw [hrs'L]; decide) hm14)
            exact ⟨rs', hrs'L, hbytes', hval'.trans (ecdsa_littleEndian_bytes64 rs), hm14, hd14⟩⟩,
        fun ⟨⟩ m14 ⟨rs', hrs'L, hbytes', hval', hm14, hd14⟩ => ?_, fun _ _ _ _ hx => hx⟩
      have hm14Full : (array64 pR4 rs' ⋆ region pRN4 32 ⋆ array64 pXS xstds ⋆ array64 pRZ2 rz2s ⋆
          array64 pZ2 z2s ⋆ array64 pOne one4 ⋆ region pZ 32 ⋆ MCore) m14 := by
        have h := sep_subst_eq_l (by fperm hm14 : (Eq m13F ⋆ array64 pR4 rs') m14) hm13FP; fperm h
      obtain ⟨rn0, rn1, rn2, rn3, hm14RN⟩ :=
        region32_to_array64 (by fperm hm14Full : (region pRN4 32 ⋆ _) m14)
      -- 8. Dispatch Stage 2 (`cmp_x_stage2`)!
      exact cmp_x_stage2 hMeq hMul hLtP hToU8 hRo hOrdAddr hOrdMem hrs'L hval' hxs2L hxs2V
        hrz2L hz2L hz2V hz2Lt hZm hmatch1 hQ (by fperm hm14RN) hd14 hUnwind7

#assert_std3 ecdsa_p256_cmp_x_coordinate_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
