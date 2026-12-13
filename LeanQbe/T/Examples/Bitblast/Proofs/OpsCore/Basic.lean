/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.Base
public import LeanQbe.T.Examples.Bitblast.Spec.OpsCore.bv_blast_bin_bitwise
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.OpsCoreTemplates
public import LeanQbe.T.Examples.Bitblast.Proofs.Lib.OpsCoreHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.TacticsPrelude

/-!
# Shared Bitwise & Arithmetic Helpers (`Proofs.OpsCore.Basic`)

Pure BitVec / Aig / Spec adapter lemmas shared across `Proofs/OpsCore/*.lean`
(`0` `Src.*` imports, `0` `Proof.*` imports).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.Proofs.OpsCore

open LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.OpsCore
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

public theorem aig_le_refl (g : Ref.Aig) : g ≤ g :=
  Ref.Aig.extends_rfl g

public theorem bv_carry_zero {w : Nat} (a b : BitVec w) (c : Bool) :
    BitVec.carry 0 a b c = c := by
  cases c <;> simp [BitVec.carry, Nat.mod_one]

public theorem sliceDenotes_bit {g : Ref.Aig} {ρ : Nat → Bool}
    {xs : List (BitVec 32)} {off w i : Nat} {v : BitVec w}
    (hle : off + w ≤ xs.length) (hi : i < w)
    (hden : SliceDenotes g ρ (litsSlice xs off w) v) :
    g.evalLit ρ (UInt32.ofBitVec (xs.getD (off + i) 0#32)) = v.getLsbD i :=
  (sliceDenotes_iff hle).mp hden i hi

public theorem bitwise_spec_adapter {op : BitVec 32} {opFn : Bool → Bool → Bool} {ug : Nat}
    (hopv : bitwiseOpValid op = true) (hfn : bitwiseOpFn op = opFn)
    (hug : bitwiseUnitGates op = ug)
    {xs : Tup Val [i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec : bvBlastBitwiseSpec opFn ug xs m Q X) :
    bvBlastBinBitwiseSpec (xs.1, xs.2.1, xs.2.2.1, xs.2.2.2.1, op, ⟨⟩) m Q X := by
  rcases xs with ⟨h, a_off, b_off, w, ⟨⟩⟩
  rcases hspec with ⟨hdr, g, aigW, htS, lits0, R, hinv0, hlits_cap, hwf, hm, hQ⟩
  refine ⟨hdr, g, aigW, htS, lits0, R, hinv0, hlits_cap, fun h0 _ => hwf h0, hm, ?_⟩
  intro ret hdr' g' aigW' htS' lits' m' hfr hgg hsz hinv' hlen hpref hle hsum hne hok hpost hoom
    hm'
  rw [hug] at hsz
  refine hQ ret hdr' g' aigW' htS' lits' m' hfr hgg hsz hinv' hlen hpref hle hsum hne
    (fun h0 hsA hsB hroom hcap hmaxg => hok h0 hopv hsA hsB hroom (hug ▸ hcap) (hug ▸ hmaxg))
    ?_ hoom hm'
  intro ho0
  obtain ⟨h0, _, hsA, hsB, hroom, hr, hl, hwf', hev⟩ := hpost ho0
  exact ⟨h0, hsA, hsB, hroom, hr, hl, hwf', fun j hj ρ => by rw [← hfn]; exact hev j hj ρ⟩

end LeanQbe.T.Examples.Bitblast.Proofs.OpsCore
