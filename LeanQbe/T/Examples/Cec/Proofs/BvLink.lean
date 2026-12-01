/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.ModuleLink
public import LeanQbe.T.Examples.Bitblast.Src.Split
public import LeanQbe.T.Examples.Bitblast.Proofs.Full
public import LeanQbe.T.Examples.Cec.Proofs.AigStrash.HtLemmas

/-!
# Bitblast Core Link Environment with Exact `bv_hash_pair` Row (`Cec.Proofs.BvLink`)

Builds `bbCoreEnvX` (disjoining `bitblastEnv` with CEC's exact `cecBvHashPairSpec` row) and
proves `bbCoreX_moduleOk : ModuleOk bbCoreEnvX bbCoreModule` by prefix-restricting
`Bitblast.Proofs.Full.bitblast_moduleOk` to the `63`-function `bbCoreModule` and discharging the
exact hash row via `bv_hash_pair_exact_wp` (`0` Src/Spec edits, `0` `Kissat.Proof.*` imports,
`0` `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Proofs.BvLink

open LeanQbe.T
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Cec.Proofs.AigStrash

/-- `bbCoreModule` environment: `bitblastEnv` enriched with CEC's exact `cecBvHashPairSpec` row
at `"bv_hash_pair"`. -/
@[expose] public def bbCoreEnvX : Env :=
  fun f as bs xs m Q X =>
    bitblastEnv f as bs xs m Q X ∨
      (f = "bv_hash_pair" ∧
        ∃ (ha : as = [i32, i32]) (hr : bs = [i32]),
          cecBvHashPairSpec (ha ▸ xs) m (hr ▸ Q) X)

/-- Concrete `Fn` record for `bv_hash_pair` at slot `4` of `bbCoreModule.fns`. -/
@[expose] public def bvHashPairFn : Fn :=
  ⟨"bv_hash_pair", [i32, i32], [i32], Bitblast.Src.Aig.bv_hash_pair_body⟩

public theorem bvHashPairFn_mem_bbCore : bvHashPairFn ∈ bbCoreModule.fns :=
  List.mem_of_getElem? (rfl : bbCoreModule.fns[4]? = some bvHashPairFn)

public theorem bbCoreEnvX_of_bitblastEnv {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : bitblastEnv f as bs xs m Q X) :
    bbCoreEnvX f as bs xs m Q X :=
  Or.inl h

public theorem bbCoreEnvX_bv_hash_pair {xs : Tup Val [i32, i32]} {m : Mem 64}
    {Q : Post [i32]} {X : XPost} (h : cecBvHashPairSpec xs m Q X) :
    bbCoreEnvX "bv_hash_pair" [i32, i32] [i32] xs m Q X :=
  Or.inr ⟨rfl, rfl, rfl, h⟩

public theorem bbCoreEnvX_row_at (i : Nat) (e : SpecEntry)
    (hi : bitblastSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by
      intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → bbCoreEnvX e.name e.as e.rs xs m Q X :=
  fun xs m Q X h => Or.inl (bitblastEnv_row_at i e hi hno xs m Q X h)

public theorem bbCoreEnvX_noExit :
    ∀ f as bs xs m Q X X',
      bbCoreEnvX f as bs xs m Q X → bbCoreEnvX f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with hbb | ⟨hnm, ha, hr, hh⟩
  · exact Or.inl (bitblastEnv_noExit f as bs xs m Q X X' hbb)
  · exact Or.inr ⟨hnm, ha, hr, cecBvHashPairSpec_xfree _ m _ X X' hh⟩

private theorem bbCore_sub_bitblast : ∀ fn ∈ bbCoreModule.fns, fn ∈ bitblastModule.fns := by
  intro fn hfn
  rw [bitblastModule_fns, bitblastFns_split]
  exact List.mem_append_left _ hfn

/-- Closed `ModuleOk` for the `63`-function `bbCoreModule` under `bbCoreEnvX`. -/
public theorem bbCoreX_moduleOk : ModuleOk bbCoreEnvX bbCoreModule := by
  have hCore : ModuleOk bitblastEnv bbCoreModule :=
    ModuleOk.prefix bitblast_moduleOk bbCoreModule_checkAcyclic bbCore_sub_bitblast
  have hnd : (bbCoreModule.fns.map Fn.name).Nodup :=
    (List.nodup_append.mp hCore.nodup).1
  refine ModuleOk.extend_env hCore (fun _ _ _ _ _ _ _ h => Or.inl h) ?_
  intro pre fn post hsplit xs m Q X h'
  rcases h' with hbb | ⟨hnm, ha, hr, hh⟩
  · exact Or.inl hbb
  · have hmem : fn ∈ bbCoreModule.fns :=
      hsplit ▸ List.mem_append_right _ List.mem_cons_self
    have heq : fn = bvHashPairFn := fn_eq_of_mem_nodup hnd hmem bvHashPairFn_mem_bbCore hnm
    subst heq
    exact Or.inr (bv_hash_pair_exact_wp bbCoreEnvX xs m Q X hh)

end LeanQbe.T.Examples.Cec.Proofs.BvLink
