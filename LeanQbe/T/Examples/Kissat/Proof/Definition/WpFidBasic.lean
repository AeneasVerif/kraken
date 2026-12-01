/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Definition.Inv
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Logic.ControlComb

/-!
# Kissat Fidelity BVE Shared Primitives (`Proof.Definition.WpFidBasic`)

Shared bitvector/arithmetic/list helpers retained for `WpFidCore*`/`WpFidSolve`/`WpFidGates`
until `DFa2` and `DBve` retire the remaining legacy `WpFid*` files.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Definition

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Definition
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Definition.Spec
open Kraken.Bedrock2.Test

open scoped FidK6Tactics M8K6bTactics

public section

namespace FidK6DefTactics

@[scoped bv_c0] theorem fid_bv32_mul_toNat (a b : BitVec 32) :
    (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 32 :=
  BitVec.toNat_mul a b

@[scoped bv_c0] theorem fid_bv32_zext64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat :=
  m6_zext32_toNat x

end FidK6DefTactics

open scoped FidK6DefTactics

local macro_rules
  | `(tactic| c0_bound) => `(tactic| first | assumption | rfl | decide | omega | fid_omega)

/-! ## 1. Shared Pure Arithmetic & Clause-Meta Helpers -/

theorem fid_list_set_idx_eq {α : Type _} (xs : List α) {i j : Nat} (h : i = j) (v : α) :
    xs.set i v = xs.set j v :=
  h ▸ rfl

theorem fid_bv32_and_ffff_toNat (x : BitVec 32) :
    (x &&& 0xFFFF#32).toNat = x.toNat % 65536 := by
  rw [BitVec.toNat_and]
  rw [show (0xFFFF#32).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem fid_sub1_mod32 (a x : Nat) (hx : 0 < x)
    (hlt : a + (x - 1) < 4294967296) :
    (a + (4294967296 - 1 + x)) % 4294967296 = a + (x - 1) := by
  rw [show a + (4294967296 - 1 + x) = (a + (x - 1)) + 4294967296 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem m8_km_core_clear_pres (x : BitVec 32) :
    ((x &&& ~~~0x80000000#32) &&& 0xFFFF#32) = (x &&& 0xFFFF#32) ∧
    ((x &&& ~~~0x80000000#32) &&& 0x40000000#32) = (x &&& 0x40000000#32) :=
  ⟨(m8_bv32_bit_disj x 0x80000000#32 0xFFFF#32 (by decide)).2,
   (m8_bv32_bit_disj x 0x80000000#32 0x40000000#32 (by decide)).2⟩

theorem m8_km_core_or_pres (x : BitVec 32) :
    ((x ||| 0x80000000#32) &&& 0xFFFF#32) = (x &&& 0xFFFF#32) ∧
    ((x ||| 0x80000000#32) &&& 0x40000000#32) = (x &&& 0x40000000#32) :=
  ⟨(m8_bv32_bit_disj x 0x80000000#32 0xFFFF#32 (by decide)).1,
   (m8_bv32_bit_disj x 0x80000000#32 0x40000000#32 (by decide)).1⟩

theorem m8_and_ffff_le (cm : BitVec 32) : (cm &&& 0xFFFF#32).toNat ≤ 65535 := by
  rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 2 ^ 16 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  omega

end

end LeanQbe.T.Examples.Kissat.Proof.Definition
