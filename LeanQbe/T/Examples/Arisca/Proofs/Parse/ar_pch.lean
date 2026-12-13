/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Spec.Parse.ar_pch
public import LeanQbe.T.Examples.Arisca.Src.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# WP Soundness Proof for `ar_pch` (`Arisca.Proofs.Parse.ar_pch`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Parse

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca.Spec.Parse
open LeanQbe.T.Examples.Arisca.Src.Parse

/-- WP soundness proof for `ar_pch` against `arPchSpec`. -/
public theorem ar_pch_wp (Γ : LeanQbe.T.Env) :
    ∀ xs m Q X, arPchSpec xs m Q X → Func.wp Γ ar_pch_body xs m Q X := by
  rintro ⟨b, n, pos, c, ⟨⟩⟩ m Q X ⟨bs, R, hn, hlen, hm, hQ⟩
  sym =>
    fsteps
    · ftactic => exact ⟨fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩
    · ftactic =>
        refine ⟨fun h => absurd ?_ ‹¬BitVec.setWidth 32 _ = BitVec.setWidth 32 c›,
          fun _ => ⟨rfl, rfl⟩⟩
        simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD]
        apply BitVec.eq_of_toNat_eq
        have := (bs.getD pos.toNat 0).toNat_lt; have := c.isLt
        simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, h.2]
    · ftactic =>
        have hlt : pos.toNat < n.toNat := by omega
        have heq : (bs.getD pos.toNat 0).toNat = c.toNat := by
          have hc := ‹BitVec.setWidth 32 _ = BitVec.setWidth 32 c›
          simp +zetaDelta only [FC.ofInt_ofBytes_take1_getD] at hc
          have h := congrArg BitVec.toNat hc
          have := (bs.getD pos.toNat 0).toNat_lt; have := c.isLt
          simp only [BitVec.toNat_setWidth, UInt8.toNat_toBitVec,
            Nat.mod_eq_of_lt (by omega : (bs.getD pos.toNat 0).toNat < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32)] at h
          exact h
        have hp1 : (pos + 1).toNat = pos.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := n.isLt; omega)]
        exact ⟨fun _ => ⟨rfl, rfl, hp1, by omega⟩, fun h => absurd ⟨hlt, heq⟩ h⟩

end LeanQbe.T.Examples.Arisca.Proofs.Parse
