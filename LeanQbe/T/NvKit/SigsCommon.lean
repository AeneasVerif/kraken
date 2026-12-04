/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.NvKit.Shard

/-!
# Shared Signature-Append & `UTblOkAt` Lifting Helpers (`NvKit.SigsCommon`)

Arch-free (`0` ISA/Kraken imports, `0` `Kissat.Proof.*` imports, `<= std3`) helpers shared across
linked `NvKit` signature tables (`Cec.NvTier2.Sigs`, `Bitblast.NvCdcl.Sigs`):
- `sub_l`, `sub_r`, `mem_take_append_left`: list-subset helpers for module slice membership.
- `findSigIdx_append_left`, `compileU_sigs_append`, `compileUBlocks_sigs_append`: prefix
  monotonicity of `compileU` when appending extra module signatures on the right.
- `utblOkAt_lift_left`, `utbl_leaf_of_sub`, `fn_names_disj_of_all`: O(1) Kissat leaf lifting,
  sub-list leaf certification, and boolean name-disjointness bridges.
-/

set_option autoImplicit false

namespace LeanQbe.T.NvKit

open LeanQbe.T

public section

/-- Subset projection onto the left operand of `a ++ b`. -/
theorem sub_l {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ a, x ∈ c := fun x hx => h x (List.mem_append_left b hx)

/-- Subset projection onto the right operand of `a ++ b`. -/
theorem sub_r {α : Type _} {a b c : List α} (h : ∀ x ∈ a ++ b, x ∈ c) :
    ∀ x ∈ b, x ∈ c := fun x hx => h x (List.mem_append_right a hx)

/-- Membership in a prefix `a` is preserved by `(a ++ b).take n` when `a.length ≤ n`. -/
theorem mem_take_append_left {α : Type _} {a b : List α} {n : Nat}
    (hlen : a.length ≤ n) {x : α} (hx : x ∈ a) : x ∈ (a ++ b).take n := by
  rw [List.take_append, List.take_of_length_le hlen]
  exact List.mem_append_left _ hx

/-- `findSigIdx` is preserved when appending additional signatures on the right. -/
theorem findSigIdx_append_left {target : SigEntry} {sigs2 : List SigEntry} :
    ∀ {sigs1 : List SigEntry} {idx res : Nat},
      findSigIdx target sigs1 idx = some res →
      findSigIdx target (sigs1 ++ sigs2) idx = some res
  | [], _, _, h => by cases h
  | s :: ss, idx, res, h => by
    dsimp only [List.cons_append, findSigIdx] at h ⊢
    cases hb : SigEntry.beq s target
    · rw [hb] at h; exact findSigIdx_append_left h
    · rw [hb] at h; exact h

mutual
/-- `compileU` is preserved when appending additional signatures on the right. -/
theorem compileU_sigs_append {sigs1 sigs2 : List SigEntry} :
    ∀ {Δ : List (List Ty)} {Γ : List Ty} {rs : List Ty} {tf : TFlat rs} {uf : UFlat},
      compileU sigs1 Δ Γ tf = some uf →
      compileU (sigs1 ++ sigs2) Δ Γ tf = some uf
  | _, _, _, .let_ op k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hop : compileOp _ op with
    | none => rw [hop] at h; cases h
    | some mk =>
      rw [hop] at h; dsimp only at h ⊢
      cases hk : compileU sigs1 _ _ k with
      | none => rw [hk] at h; cases h
      | some uk =>
        rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .load t a k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hsc : scalarMemCode t with
    | none => rw [hsc] at h; cases h
    | some nb =>
      cases ha : compileUArg _ i64 a with
      | none => rw [hsc, ha] at h; cases h
      | some ua =>
        rw [hsc, ha] at h; dsimp only at h ⊢
        cases hk : compileU sigs1 _ _ k with
        | none => rw [hk] at h; cases h
        | some uk =>
          rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .store v a k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hsc : scalarMemCode _ with
    | none => rw [hsc] at h; cases h
    | some nb =>
      cases hv : compileUArg _ _ v with
      | none => rw [hsc, hv] at h; cases h
      | some uv =>
        cases ha : compileUArg _ i64 a with
        | none => rw [hsc, hv, ha] at h; cases h
        | some ua =>
          rw [hsc, hv, ha] at h; dsimp only at h ⊢
          cases hk : compileU sigs1 _ _ k with
          | none => rw [hk] at h; cases h
          | some uk =>
            rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .call f bs args k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hidx : findSigIdx (f, _, bs) sigs1 0 with
    | none => rw [hidx] at h; cases h
    | some fnId =>
      cases ha : compileUArgs _ args with
      | none => rw [hidx, ha] at h; cases h
      | some uargs =>
        rw [hidx, ha] at h; rw [findSigIdx_append_left hidx]; dsimp only at h ⊢
        cases hk : compileU sigs1 _ _ k with
        | none => rw [hk] at h; cases h
        | some uk =>
          rw [hk] at h; rw [compileU_sigs_append hk]; exact h
  | _, _, _, .jnz c t e, _, h => by
    dsimp only [compileU] at h ⊢
    cases hc : compileUArg _ .bool c with
    | none => rw [hc] at h; cases h
    | some uc =>
      cases ht : compileU sigs1 _ _ t with
      | none => rw [hc, ht] at h; cases h
      | some ut =>
        cases he : compileU sigs1 _ _ e with
        | none => rw [hc, ht, he] at h; cases h
        | some ue =>
          rw [hc, ht, he] at h
          rw [compileU_sigs_append ht, compileU_sigs_append he]
          exact h
  | _, _, _, .jump j args, _, h => h
  | _, _, _, .ret vs, _, h => h
  | _, _, _, .exit _ _, _, h => by cases h
  | _, _, _, .hlt, _, h => h
  | _, _, _, .group bodies k, _, h => by
    dsimp only [compileU] at h ⊢
    cases hb : compileUBlocks sigs1 _ _ bodies [] with
    | none => rw [hb] at h; cases h
    | some ubs =>
      cases hk : compileU sigs1 _ _ k with
      | none => rw [hb, hk] at h; cases h
      | some uk =>
        rw [hb, hk] at h
        rw [compileUBlocks_sigs_append hb, compileU_sigs_append hk]
        exact h

/-- `compileUBlocks` is preserved when appending additional signatures on the right. -/
theorem compileUBlocks_sigs_append {sigs1 sigs2 : List SigEntry} :
    ∀ {Δ : List (List Ty)} {Γ : List Ty} {rs : List Ty} {sig : List (List Ty)}
      {bodies : TBlocks rs sig} {acc ubs : List UFlat},
      compileUBlocks sigs1 Δ Γ bodies acc = some ubs →
      compileUBlocks (sigs1 ++ sigs2) Δ Γ bodies acc = some ubs
  | _, _, _, [], .nil, _, _, h => h
  | _, _, _, _ :: _, .cons b bs, acc, _, h => by
    change (match compileU sigs1 _ _ b with
      | some ub => compileUBlocks sigs1 _ _ bs (ub :: acc)
      | none => none) = some _ at h
    change (match compileU (sigs1 ++ sigs2) _ _ b with
      | some ub => compileUBlocks (sigs1 ++ sigs2) _ _ bs (ub :: acc)
      | none => none) = some _
    cases hb : compileU sigs1 _ _ b with
    | none => rw [hb] at h; cases h
    | some ub =>
      rw [hb] at h; rw [compileU_sigs_append hb]
      exact compileUBlocks_sigs_append h
end

/-- Lift any certified `UTblOkAt` leaf from `(M, sigs1)` into `(M', sigs1 ++ sigs2)` in O(1)
without re-running `compileU`. -/
theorem utblOkAt_lift_left {M M' : Module} {sigs1 sigs2 : List SigEntry}
    {fnId : Nat} {uf : UFlat}
    (hsub : ∀ fn ∈ M.fns, fn ∈ M'.fns)
    (hok : UTblOkAt M sigs1 0 fnId (.leaf uf)) :
    UTblOkAt M' (sigs1 ++ sigs2) 0 fnId (.leaf uf) := by
  cases hok with
  | @leaf _ _ fn hmem hsig hwf hcomp =>
    have hlt : fnId < sigs1.length := by
      cases Nat.lt_or_ge fnId sigs1.length with
      | inl h => exact h
      | inr hge => rw [List.getElem?_eq_none hge] at hsig; cases hsig
    have hsig' : (sigs1 ++ sigs2)[fnId]? = some fn.sig := by
      rw [List.getElem?_append_left hlt]
      exact hsig
    exact .leaf (hsub fn hmem) hsig' hwf (compileU_sigs_append hcomp)

/-- Certify one `UTblOkAt` leaf for `M` from `xs[localIdx]? = some fn` inside `tgtFns ⊆ M.fns`. -/
theorem utbl_leaf_of_sub {M : Module} {sigs : List SigEntry} {tgtFns xs : List Fn}
    {localIdx fnId : Nat} {fn : Fn} {uf : UFlat}
    (hin : ∀ f ∈ tgtFns, f ∈ M.fns) (hwf : ∀ f ∈ tgtFns, f.Wf)
    (hsub : ∀ f ∈ xs, f ∈ tgtFns) (hget : xs[localIdx]? = some fn)
    (hsig : sigs[fnId]? = some fn.sig)
    (hcomp : compileU sigs [] (pushTypes fn.as []) (reifyFunc fn.body) = some uf) :
    UTblOkAt M sigs 0 fnId (.leaf uf) :=
  have hmem : fn ∈ tgtFns := hsub fn (List.mem_of_getElem? hget)
  .leaf (hin fn hmem) hsig (hwf fn hmem) hcomp

/-- Convert a boolean `List.all` name-disjointness witness into universal non-membership. -/
theorem fn_names_disj_of_all {fs1 fs2 : List Fn}
    (hall : (fs1.map Fn.name).all (fun s => !(fs2.map Fn.name).contains s) = true) :
    ∀ s ∈ fs1.map Fn.name, s ∉ fs2.map Fn.name := by
  intro s hs hmem
  have h1 := List.all_eq_true.mp hall s hs
  rw [List.contains_iff_mem.mpr hmem] at h1
  cases h1

end

end LeanQbe.T.NvKit
